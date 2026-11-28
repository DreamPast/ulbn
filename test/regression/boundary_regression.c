/* Regression tests for boundary fixes; see BOUNDARY_AUDIT_ZH.md. */
#include "ulbn.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static const ulbn_alloc_t* A;
static int g_failures = 0;

#define CK(cond)                                                       \
  do {                                                                 \
    if(!(cond)) {                                                      \
      (void)fprintf(stderr, "FAIL %s:%d: %s\n", __FILE__, __LINE__, #cond); \
      ++g_failures;                                                    \
    }                                                                  \
  } while(0)


/**********************
 * Small value helpers *
 **********************/

static ulbi_t g_pool[32];
static unsigned g_pool_used = 0;

static void pool_clear(void) {
  unsigned i;
  for(i = 0; i < g_pool_used; ++i) ulbi_deinit(A, &g_pool[i]);
  g_pool_used = 0;
}

static ulbi_t* slot(void) {
  ulbi_t* p;
  CK(g_pool_used < 32);
  p = &g_pool[g_pool_used++];
  ulbi_init(p);
  return p;
}

static ulbi_t* dec(const char* s) {
  ulbi_t* p = slot();
  if(ulbi_set_string(A, p, s, 10) != 0) {
    (void)fprintf(stderr, "FAIL: cannot parse literal %s\n", s);
    ++g_failures;
  }
  return p;
}

static ulbi_t* num(ulbn_slimb_t v) {
  ulbi_t* p = slot();
  ulbi_set_slimb(p, v);
  return p;
}

static void ck_dec(const ulbi_t* x, const char* want) {
  size_t len = 0, alloced = 0;
  char* s = ulbi_to_string_alloc(A, &len, &alloced, ul_nullptr, ul_nullptr, x, 10);
  if(s == ul_nullptr) {
    (void)fprintf(stderr, "FAIL: to_string_alloc returned NULL, want %s\n", want);
    ++g_failures;
    return;
  }
  if(strcmp(s, want) != 0) {
    (void)fprintf(stderr, "FAIL: got %s, want %s\n", s, want);
    ++g_failures;
  }
  ulbn_dealloc(A, s, alloced);
}


/******************************
 * Failing allocator for OOM  *
 ******************************/

static int g_fail_at = 0;
static int g_alloc_calls = 0;
static long g_live = 0;

static void* fail_alloc(void* opaque, void* ptr, size_t on, size_t nn) {
  (void)opaque;
  (void)on;
  if(nn == 0) {
    if(ptr != ul_nullptr) {
      free(ptr);
      --g_live;
    }
    return ul_nullptr;
  }
  ++g_alloc_calls;
  if(g_fail_at > 0 && g_alloc_calls >= g_fail_at) return ul_nullptr;
  {
    void* np = realloc(ptr, nn);
    if(np == ul_nullptr) return ul_nullptr;
    if(ptr == ul_nullptr) ++g_live;
    return np;
  }
}

static void fail_alloc_reset(int fail_at) {
  g_fail_at = fail_at;
  g_alloc_calls = 0;
  g_live = 0;
}


/****************
 * Test cases   *
 ****************/

static void test_sar_carry(void) {
  ulbi_t *a, *r;

  pool_clear();
  a = dec("-65535");
  r = slot();
  CK(ulbi_sar_bits(A, r, a, (ulbn_bits_t)8) == 0);
  ck_dec(r, "-256");
  pool_clear();

  a = dec("-340282366920938463444927863358058659841");
  r = slot();
  CK(ulbi_sar_bits(A, r, a, (ulbn_bits_t)64) == 0);
  ck_dec(r, "-18446744073709551616");
  pool_clear();
}

static void test_divmod_alias(void) {
  ulbi_t *a, *b, *q, *r;

  /* qo aliases ao with |a| < |b| */
  pool_clear();
  a = dec("3");
  b = dec("1000000000000000000000000000000");
  r = slot();
  CK(ulbi_divmod(A, a, r, a, b) == 0);
  ck_dec(a, "0");
  ck_dec(r, "3");
  pool_clear();

  /* ro aliases ao */
  a = dec("7");
  b = dec("3");
  q = slot();
  CK(ulbi_divmod(A, q, a, a, b) == 0);
  ck_dec(q, "2");
  ck_dec(a, "1");
  pool_clear();
}

static void test_divmod_2exp_alias(void) {
  ulbi_t *a, *r;

  pool_clear();
  a = dec("7");
  r = slot();
  CK(ulbi_divmod_2exp_bits(A, a, r, a, (ulbn_bits_t)200) == 0);
  ck_dec(a, "0");
  ck_dec(r, "7");
  pool_clear();
}

static void test_divmod_2exp_ex_rounding(void) {
  ulbi_t *a, *q, *r;

  /* exact division with e = 1 (shift2 == 1) must not see a rest bit */
  pool_clear();
  a = dec("8");
  q = slot();
  r = slot();
  CK(ulbi_divmod_2exp_bits_ex(A, q, r, a, (ulbn_bits_t)1, ULBN_ROUND_UP) == 0);
  ck_dec(q, "4");
  ck_dec(r, "0");
  pool_clear();

  a = dec("2");
  q = slot();
  r = slot();
  CK(ulbi_divmod_2exp_bits_ex(A, q, r, a, (ulbn_bits_t)1, ULBN_ROUND_UP) == 0);
  ck_dec(q, "1");
  ck_dec(r, "0");
  pool_clear();

  /* exact tie 2**64 / 2**65 */
  a = dec("18446744073709551616");
  q = slot();
  r = slot();
  CK(ulbi_divmod_2exp_bits_ex(A, q, r, a, (ulbn_bits_t)65, ULBN_ROUND_HALF_DOWN) == 0);
  ck_dec(q, "0");
  ck_dec(r, "18446744073709551616");
  CK(ulbi_divmod_2exp_bits_ex(A, q, r, a, (ulbn_bits_t)65, ULBN_ROUND_HALF_EVEN) == 0);
  ck_dec(q, "0");
  CK(ulbi_divmod_2exp_bits_ex(A, q, r, a, (ulbn_bits_t)65, ULBN_ROUND_HALF_ODD) == 0);
  ck_dec(q, "1");
  pool_clear();
}

static void test_root_negative_unit(void) {
  ulbi_t *a, *e, *so, *ro;

  pool_clear();
  a = dec("-1");
  e = dec("-1");
  so = slot();
  ro = slot();
  CK(ulbi_rootrem(A, so, ro, a, e) == 0);
  ck_dec(so, "-1");
  ck_dec(ro, "0");
  CK(ulbi_root(A, so, a, e) == 0);
  ck_dec(so, "-1");
  pool_clear();

  a = dec("1");
  e = dec("-1");
  so = slot();
  CK(ulbi_root(A, so, a, e) == 0);
  ck_dec(so, "1");
  pool_clear();
}

static void test_pow_zero_zero(void) {
  ulbi_t *a, *e, *r;

  pool_clear();
  a = dec("0");
  e = dec("0");
  r = slot();
  CK(ulbi_pow_ulong(A, r, a, (ulbn_ulong_t)0) == 0);
  ck_dec(r, "1");
  CK(ulbi_pow_slong(A, r, a, (ulbn_slong_t)0) == 0);
  ck_dec(r, "1");
  CK(ulbi_pow(A, r, a, e) == 0);
  ck_dec(r, "1");
  pool_clear();

  a = dec("0");
  e = dec("3");
  r = slot();
  CK(ulbi_pow(A, r, a, e) == 0);
  ck_dec(r, "0");
  CK(ulbi_pow_slong(A, r, a, (ulbn_slong_t)3) == 0);
  ck_dec(r, "0");
  pool_clear();
}

static void test_pow_alias_exponent(void) {
  ulbi_t *a, *b;

  pool_clear();
  a = dec("2");
  b = dec("10");
  CK(ulbi_pow(A, b, a, b) == 0);
  ck_dec(b, "1024");
  pool_clear();
}

static void test_gcd_alias_b(void) {
  ulbi_t *a, *b;

  pool_clear();
  a = dec("2147483647");
  b = dec("-2");
  CK(ulbi_gcd(A, b, a, b) == 0);
  ck_dec(b, "1");
  pool_clear();
}

static void test_lcm_alias(void) {
  ulbi_t *a, *b;

  pool_clear();
  a = dec("4");
  b = dec("6");
  CK(ulbi_lcm(A, a, a, b) == 0);
  ck_dec(a, "12");
  pool_clear();

  a = dec("4");
  b = dec("6");
  CK(ulbi_lcm(A, b, a, b) == 0);
  ck_dec(b, "12");
  pool_clear();

  /* ro aliases both inputs (all three are the same object) */
  a = dec("6");
  CK(ulbi_lcm(A, a, a, a) == 0);
  ck_dec(a, "6");
  pool_clear();

  a = dec("-4");
  CK(ulbi_lcm(A, a, a, a) == 0);
  ck_dec(a, "4");
  pool_clear();

  a = dec("0");
  CK(ulbi_lcm(A, a, a, a) == 0);
  ck_dec(a, "0");
  pool_clear();
}

static void test_gcdext_alias_b(void) {
  ulbi_t *a, *b;

  pool_clear();
  a = dec("12");
  b = dec("18");
  CK(ulbi_gcdext(A, b, ul_nullptr, ul_nullptr, a, b) == 0);
  ck_dec(b, "6");
  pool_clear();
}

static void test_invert_failure(void) {
  ulbi_t *a, *m, *r;

  pool_clear();
  a = dec("2");
  m = dec("4");
  r = slot();
  CK(ulbi_invert(A, r, a, m) == ULBN_ERR_INVALID);
  ck_dec(r, "0");

  a = dec("3");
  m = dec("7");
  CK(ulbi_invert(A, r, a, m) == 0);
  /* -2 is a valid modular inverse of 3 modulo 7 (3 * -2 = -6 = 1 (mod 7)) */
  ck_dec(r, "-2");
  pool_clear();
}

static void test_to_string_negative_base(void) {
  ulbi_t* x;
  char* s;
  size_t len = 0, alloced = 0;

  pool_clear();
  x = dec("255");
  s = ulbi_to_string_alloc(A, &len, &alloced, ul_nullptr, ul_nullptr, x, -16);
  CK(s != ul_nullptr);
  if(s != ul_nullptr) {
    CK(strcmp(s, "ff") == 0);
    ulbn_dealloc(A, s, alloced);
  }
  s = ulbi_to_string_alloc(A, &len, &alloced, ul_nullptr, ul_nullptr, x, -10);
  CK(s != ul_nullptr);
  if(s != ul_nullptr) {
    CK(strcmp(s, "255") == 0);
    ulbn_dealloc(A, s, alloced);
  }

  /* p_len is documented as optional */
  s = ulbi_to_string_alloc(A, ul_nullptr, &alloced, ul_nullptr, ul_nullptr, x, 16);
  CK(s != ul_nullptr);
  if(s != ul_nullptr) {
    CK(strcmp(s, "FF") == 0);
    ulbn_dealloc(A, s, alloced);
  }
  pool_clear();
}

static void test_as_uint_bits_range(void) {
  ulbi_t* a;
  ulbi_t* r;

  pool_clear();
  a = dec("-1");
  r = slot();
  CK(ulbi_as_uint_bits(A, r, a, (ulbn_bits_t)((ulbn_bits_t)1 << 40)) == ULBN_ERR_EXCEED_RANGE);
  pool_clear();
}

#if ULBN_CONF_HAS_DOUBLE
static void test_set_double_nonfinite(void) {
  ulbi_t* x;
  double inf = strtod("inf", ul_nullptr);
  double nanv = strtod("nan", ul_nullptr);

  pool_clear();
  x = num((ulbn_slimb_t)7);
  CK(ulbi_set_double(A, x, inf) == ULBN_ERR_INVALID);
  ck_dec(x, "0");
  x = num((ulbn_slimb_t)7);
  CK(ulbi_set_double(A, x, nanv) == ULBN_ERR_INVALID);
  ck_dec(x, "0");
  pool_clear();
}
#endif

static void test_sal_oom(void) {
  ulbn_alloc_t fa;
  ulbi_t* a;
  ulbi_t r;
  int err;

  fa.alloc_func = fail_alloc;
  fa.alloc_opaque = ul_nullptr;

  pool_clear();
  a = num((ulbn_slimb_t)1);
  ulbi_init(&r);

  fail_alloc_reset(1);
  err = ulbi_sal_bits(&fa, &r, a, (ulbn_bits_t)100);
  CK(err == ULBN_ERR_NOMEM);
  CK(g_live == 0);

  fail_alloc_reset(2);
  err = ulbi_sal_bits(&fa, &r, a, (ulbn_bits_t)100);
  CK(err == 0);
  ulbi_deinit(&fa, &r);
  CK(g_live == 0);
  pool_clear();
}

static void test_resetbit_oom(void) {
  ulbn_alloc_t fa;
  ulbi_t* a;
  int err;

  fa.alloc_func = fail_alloc;
  fa.alloc_opaque = ul_nullptr;

  /* -2^64 has bit 64 set; clearing it needs a third limb because the
     magnitude already occupies two limbs. */
  pool_clear();
  a = slot();
  CK(ulbi_set_2exp_bits(A, a, (ulbn_bits_t)64) == 0);
  CK(ulbi_neg(A, a, a) == 0);
  fail_alloc_reset(1);
  err = ulbi_resetbit_bits(&fa, a, (ulbn_bits_t)64);
  CK(err == ULBN_ERR_NOMEM);
  CK(g_live == 0);
  ck_dec(a, "-18446744073709551616");
  pool_clear();

  /* ulbi_combit_bits reaches the same branch: the bit is set, so it
     resets it instead of setting it. */
  a = slot();
  CK(ulbi_set_2exp_bits(A, a, (ulbn_bits_t)64) == 0);
  CK(ulbi_neg(A, a, a) == 0);
  fail_alloc_reset(1);
  err = ulbi_combit_bits(&fa, a, (ulbn_bits_t)64);
  CK(err == ULBN_ERR_NOMEM);
  CK(g_live == 0);
  ck_dec(a, "-18446744073709551616");
  pool_clear();
}

static void test_to_string_oom(void) {
  ulbn_alloc_t fa;
  ulbi_t* x;
  ulbi_t* e;
  int k;

  fa.alloc_func = fail_alloc;
  fa.alloc_opaque = ul_nullptr;

  pool_clear();
  x = slot();
  e = dec("3000");
  CK(ulbi_set_2exp(A, x, e) == 0);

  for(k = 1; k <= 12; ++k) {
    size_t len = 0, alloced = 0;
    char* s;
    fail_alloc_reset(k);
    s = ulbi_to_string_alloc(&fa, &len, &alloced, ul_nullptr, ul_nullptr, x, 16);
    if(s != ul_nullptr) {
      CK(len == (size_t)751);
      ulbn_dealloc(&fa, s, alloced);
    }
    CK(g_live == 0);
  }

  {
    size_t len = 0, alloced = 0;
    char* s = ulbi_to_string_alloc(A, &len, &alloced, ul_nullptr, ul_nullptr, x, 16);
    CK(s != ul_nullptr);
    if(s != ul_nullptr) {
      CK(len == (size_t)751);
      ulbn_dealloc(A, s, alloced);
    }
  }
  pool_clear();
}

int main(void) {
  ulbn_startup();
  A = ulbn_default_alloc();

  test_sar_carry();
  test_divmod_alias();
  test_divmod_2exp_alias();
  test_divmod_2exp_ex_rounding();
  test_root_negative_unit();
  test_pow_zero_zero();
  test_pow_alias_exponent();
  test_gcd_alias_b();
  test_lcm_alias();
  test_gcdext_alias_b();
  test_invert_failure();
  test_to_string_negative_base();
  test_as_uint_bits_range();
#if ULBN_CONF_HAS_DOUBLE
  test_set_double_nonfinite();
#endif
  test_sal_oom();
  test_resetbit_oom();
  test_to_string_oom();

  if(g_failures != 0) {
    (void)fprintf(stderr, "%d regression test(s) failed\n", g_failures);
    return 1;
  }
  (void)puts("all regression tests passed");
  return 0;
}
