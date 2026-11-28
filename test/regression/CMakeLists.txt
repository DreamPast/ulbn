cmake_minimum_required(VERSION 3.10)

project(ulbn-test-regression)
set(CMAKE_EXPORT_COMPILE_COMMANDS ON)



set(TEST_LIST
  boundary_regression
)

foreach(TEST_ENTRY ${TEST_LIST})
  set(TEST_NAME ulbn-test-regression-${TEST_ENTRY})

  add_executable(${TEST_NAME} ${TEST_ENTRY}.c)
  target_include_directories(${TEST_NAME} PRIVATE ${PROJECT_SOURCE_DIR}/../../)
  target_link_libraries(${TEST_NAME} PRIVATE ulbn)

  if(CMAKE_COMPILER_IS_GNUCXX)
    target_compile_options(${TEST_NAME} PRIVATE
      ${GNUC_ALL_C_WARNINGS} ${GNUC_CLOSE_WARNINGS})
  elseif(CMAKE_CXX_COMPILER_ID STREQUAL "Clang")
    target_compile_options(${TEST_NAME} PRIVATE
      ${CLANG_ALL_C_WARNINGS} ${CLANG_CLOSE_WARNINGS})
  elseif(MSVC)
    target_compile_options(${TEST_NAME} PRIVATE ${MSVC_ALL_WARNINGS} ${MSVC_CLOSE_WARNINGS})
  endif()

  if(UNIX)
    target_link_libraries(${TEST_NAME} PRIVATE m)
  endif()

  add_test(NAME ${TEST_NAME} COMMAND ${TEST_NAME})
endforeach()
