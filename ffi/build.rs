use std::{env, path::PathBuf, process::Command};
fn main() {
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    let obj = out.join("hooks.o");
    let lib = out.join("libhooks.a");
    assert!(Command::new("cc")
        .args([
            "-O2",
            "-fPIC",
            "-fvisibility=hidden",
            "-Werror=frame-larger-than=2048",
            "-I../include",
            "-c",
            "src/hooks.c",
            "-o"
        ])
        .arg(&obj)
        .status()
        .unwrap()
        .success());
    assert!(Command::new("ar")
        .arg("crs")
        .arg(&lib)
        .arg(&obj)
        .status()
        .unwrap()
        .success());
    println!("cargo:rustc-link-search=native={}", out.display());
    println!("cargo:rustc-link-lib=static=hooks");
    println!("cargo:rustc-link-lib=c");
    println!(
        "cargo:rustc-link-arg=-Wl,--version-script={}/exports.map",
        env::var("CARGO_MANIFEST_DIR").unwrap()
    );
    println!("cargo:rustc-link-arg=-Wl,-z,defs");
    println!("cargo:rerun-if-changed=src/hooks.c");
    println!("cargo:rerun-if-changed=../include/rupti.h");
}
