cmake_minimum_required(VERSION 3.18)
project(rupti VERSION 0.1.0 LANGUAGES C)
set(CMAKE_C_STANDARD 11)
set(CMAKE_C_STANDARD_REQUIRED ON)
include(GNUInstallDirs)
find_program(CARGO cargo REQUIRED)
find_package(Threads REQUIRED)
set(RUPTI_RUST_TARGET "" CACHE STRING "Optional Linux Rust target triple")
set(root "${CMAKE_CURRENT_SOURCE_DIR}")
set(output "${root}/target")
if(RUPTI_RUST_TARGET)
  set(args --target "${RUPTI_RUST_TARGET}")
  string(TOUPPER "${RUPTI_RUST_TARGET}" triple)
  string(REPLACE "-" "_" triple "${triple}")
  set(linker "CARGO_TARGET_${triple}_LINKER=${CMAKE_C_COMPILER}")
  string(APPEND output "/${RUPTI_RUST_TARGET}")
endif()
string(APPEND output "/release")
add_custom_target(rupti_build ALL
  COMMAND ${CMAKE_COMMAND} -E env ${linker} ${CARGO} rustc --crate-type staticlib,cdylib --locked --release
          --target-dir "${root}/target" -p rupti --no-default-features --features c-abi ${args}
  WORKING_DIRECTORY "${root}"
  BYPRODUCTS "${output}/librupti.so" "${output}/librupti.a" VERBATIM)
foreach(kind IN ITEMS static shared)
  if(kind STREQUAL static)
    set(ext a)
  else()
    set(ext so)
  endif()
  string(TOUPPER "${kind}" type)
  add_library(rupti::${kind} ${type} IMPORTED GLOBAL)
  set_target_properties(rupti::${kind} PROPERTIES
    IMPORTED_LOCATION "${output}/librupti.${ext}"
    INTERFACE_INCLUDE_DIRECTORIES "${root}/include"
    INTERFACE_LINK_LIBRARIES Threads::Threads)
  add_dependencies(rupti::${kind} rupti_build)
  install(FILES "${output}/librupti.${ext}" DESTINATION ${CMAKE_INSTALL_LIBDIR})
endforeach()
option(RUPTI_EXAMPLES "Build the ring reader and timeline exporter" OFF)
if(RUPTI_EXAMPLES)
  add_executable(trace_export examples/trace_export.c)
  target_link_libraries(trace_export PRIVATE rupti::shared)
  add_executable(rupti_reader examples/reader.c)
  target_link_libraries(rupti_reader PRIVATE rupti::shared rt)
endif()
configure_file(rupti.pc.in rupti.pc @ONLY)
install(FILES include/rupti.h DESTINATION ${CMAKE_INSTALL_INCLUDEDIR})
install(FILES "${CMAKE_CURRENT_BINARY_DIR}/rupti.pc" DESTINATION ${CMAKE_INSTALL_LIBDIR}/pkgconfig)

option(RUPTI_CUPTI "Build the CUDA 12 and 13 activity libraries" ON)
if(RUPTI_CUPTI)
  add_custom_target(rupti_cupti ALL
    COMMAND ${CMAKE_COMMAND} -E env ${linker} "CARGO_TARGET_DIR=${root}/target"
            "${root}/cupti/build.sh" ${RUPTI_RUST_TARGET}
    WORKING_DIRECTORY "${root}"
    BYPRODUCTS "${output}/librupti_cupti.so" "${output}/librupti_cupti.so.12"
               "${output}/libcupti.so.13" "${output}/libcupti.so.12" VERBATIM)
  install(FILES "${output}/librupti_cupti.so" "${output}/librupti_cupti.so.12"
                "${output}/libcupti.so.13" "${output}/libcupti.so.12"
          DESTINATION ${CMAKE_INSTALL_LIBDIR})
endif()
