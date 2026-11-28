#include "test.hpp"

#include <iomanip>
#include <sstream>
#include <string>
#include <vector>

/* Regression tests for the second boundary-audit round: division by zero in
 * `%=` / `isDivisible`, the `fromLimbs` pointer overload, `moveFrom(nullptr)`,
 * wide-character strings that are not NUL terminated, and the formatting
 * subsystem (`std::format` and `operator<<`). */

namespace {

void testModuloByZero() {
  puts("======Test Modulo By Zero");

  BigInt a(1234567);
  /* use a slim-typed zero so that the `FitSlimb` overload is selected even
   * when `ulbn_slimb_t` is narrower than `int` */
  const ulbn_slimb_t zero = 0;
  T_assert_exception([&] { a %= zero; }, ULBN_ERR_DIV_BY_ZERO);
  T_assert_eq(a, 1234567);

  T_assert_exception([&] { a %= BigInt(0); }, ULBN_ERR_DIV_BY_ZERO);
  /* The C API documents that the outputs are set to zero on division by zero,
   * so the BigInt overload clears the dividend before throwing. */
  T_assert_eq(a, 0);

  T_assert_exception([&] { (void)(a % zero); }, ULBN_ERR_DIV_BY_ZERO);
}

void testIsDivisibleByZero() {
  puts("======Test Is Divisible By Zero");

  T_assert(!BigInt(10).isDivisible(0));
  T_assert(!BigInt(10).isDivisible(BigInt(0)));
  T_assert(!BigInt(0).isDivisible(0));

  T_assert(BigInt(10).isDivisible(5));
  T_assert(BigInt(10).isDivisible(BigInt(5)));
  T_assert(!BigInt(10).isDivisible(3));
}

void testFromLimbsPointer() {
  puts("======Test From Limbs (pointer, length)");

  const ulbn_limb_t limbs[2] = { 3, 5 };
  const BigInt value = BigInt::fromLimbs(limbs, 2);
  const BigInt expect = BigInt(3) + (BigInt(5) << (sizeof(ulbn_limb_t) * CHAR_BIT));
  T_assert_eq(value, expect);
  T_assert_eq(value.limbs().size(), 2);
}

void testMoveFromNull() {
  puts("======Test Move From Null");

  BigInt value = BigInt::from2Exp(100000);
  T_assert(value.limbs().size() > 1);
  value.moveFrom(nullptr);
  T_assert_eq(value, 0);
  T_assert(value.limbs().empty());
}

void testWideStringWithoutNul() {
  puts("======Test Wide String Without NUL");

  const wchar_t text[] = L"12345678901234567890";
  T_assert_eq(BigInt(text, sizeof(text) / sizeof(text[0]) - 1), "12345678901234567890"_bi);

  const std::vector<wchar_t> raw{ L'4', L'2' };
  T_assert_eq(BigInt(raw.data(), raw.size()), 42);
  T_assert_eq(BigInt::fromString(raw.data(), raw.size()), 42);
  T_assert_eq(BigInt(std::wstring_view(L"77")), 77);
}

void testStdFormat() {
  puts("======Test std::format");

#if defined(__cpp_lib_format) && __cpp_lib_format >= 201907L
  T_assert_eq(std::format("{}", BigInt(-123)), "-123");
  T_assert_eq(std::format("{:10}", BigInt(-123)), "      -123");
  T_assert_eq(std::format("{:<10}", BigInt(-123)), "-123      ");
  T_assert_eq(std::format("{:>10}", BigInt(-123)), "      -123");
  T_assert_eq(std::format("{:^10}", BigInt(-123)), "   -123   ");
  T_assert_eq(std::format("{:08}", BigInt(-123)), "-0000123");
  T_assert_eq(std::format("{:#x}", BigInt(0xABCDEF)), "0xabcdef");
  T_assert_eq(std::format("{:#X}", BigInt(0xABCDEF)), "0XABCDEF");
  T_assert_eq(std::format("{:#010x}", BigInt(0xABCDEF)), "0x00abcdef");
  T_assert_eq(std::format("{:#b}", BigInt(5)), "0b101");
  T_assert_eq(std::format("{:#B}", BigInt(5)), "0B101");
#else
  puts("std::format is not available, skipped");
#endif
}

void testOstreamFormat() {
  puts("======Test Ostream Format");

  {
    std::ostringstream out;
    out << std::hex << std::showbase << std::uppercase << BigInt(0xABCDEF);
    T_assert_eq(out.str(), "0XABCDEF");
  }
  {
    std::ostringstream out;
    out << std::hex << std::showbase << std::nouppercase << BigInt(0xABCDEF);
    T_assert_eq(out.str(), "0xabcdef");
  }
  {
    std::ostringstream out;
    out << std::dec << std::noshowbase << std::setw(10) << std::setfill('*') << BigInt(-123);
    T_assert_eq(out.str(), "******-123");
  }
  {
    std::ostringstream out;
    out << std::dec << std::setfill('*') << std::left << std::setw(10) << BigInt(-123);
    T_assert_eq(out.str(), "-123******");
  }
  {
    std::ostringstream out;
    out << std::dec << std::setfill('*') << std::internal << std::showpos << std::setw(10) << BigInt(123);
    T_assert_eq(out.str(), "+******123");
  }
  {
    std::ostringstream out;
    out << std::dec << std::setfill('0') << std::internal << std::showpos << std::setw(8) << BigInt(123);
    T_assert_eq(out.str(), "+0000123");
  }
}

#if defined(__cpp_lib_format) && __cpp_lib_format >= 201907L
void testStdFormatMatchesInt() {
  puts("======Test Std Format Matches Int");

  /* Compare against the implementation's own integer formatting for the
   * specifiers this wrapper supports.  `std::vformat` bypasses the compile-time
   * format-string check so that the specs can live in a table. */
  const std::string specs[] = {
      "{}",      "{:10}",   "{:<10}",   "{:>10}",   "{:^10}",  "{:08}",
      "{:+}",    "{: }",    "{:#x}",    "{:#X}",    "{:#o}",   "{:#b}",
      "{:#B}",   "{:#010x}", "{:x}",    "{:X}",     "{:o}",    "{:+010d}",
      "{:#12x}", "{:*<12}", "{:*>12}",  "{:*^12}",  "{:#010o}",
  };
  const long long values[] = {-123, 0, 123, -1, 255, 4096, -4096};

  for(long long v : values) {
    BigInt x(v);
    for(const std::string& spec : specs) {
      const std::string expected = std::vformat(spec, std::make_format_args(v));
      const std::string actual = std::vformat(spec, std::make_format_args(x));
      T_assert_eq(actual, expected);
    }
  }
}
#endif

void testWideCharOutput() {
  puts("======Test Wide Char Output");

  {
    std::wostringstream out;
    out << std::hex << std::showbase << std::uppercase << BigInt(0xABCDEF);
    T_assert(out.str() == L"0XABCDEF");
  }
  {
    std::wostringstream out;
    out << std::dec << std::setfill(L'*') << std::left << std::setw(10) << BigInt(-123);
    T_assert(out.str() == L"-123******");
  }
#if defined(__cpp_lib_format) && __cpp_lib_format >= 201907L
  T_assert(std::format(L"{:#010x}", BigInt(0xABCDEF)) == L"0x00abcdef");
#endif
}

void test() {
  testModuloByZero();
  testIsDivisibleByZero();
  testFromLimbsPointer();
  testMoveFromNull();
  testWideStringWithoutNul();
  testStdFormat();
  testOstreamFormat();
  testWideCharOutput();
#if defined(__cpp_lib_format) && __cpp_lib_format >= 201907L
  testStdFormatMatchesInt();
#endif
}

}  // namespace

int main() {
  testIt(test);
  return 0;
}
