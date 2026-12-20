use std::{env, path::PathBuf, process::Command};
fn main() {
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    let obj = out.join("hooks.o");
    let lib = out.join("libhooks.a");
    let arm = env::var("TARGET").unwrap() == "aarch64-unknown-linux-gnu"
        && env::var("HOST").unwrap() != env::var("TARGET").unwrap();
    {
        let rustc = env::var("RUSTC").unwrap();
        let root = Command::new(rustc)
            .args(["--print", "sysroot"])
            .output()
            .unwrap();
        let root = String::from_utf8(root.stdout).unwrap();
        println!(
            "cargo:rustc-link-arg=-B{}/lib/rustlib/{}/bin/gcc-ld",
            root.trim(),
            env::var("HOST").unwrap()
        );
        println!("cargo:rustc-link-arg=-fuse-ld=lld");
    }
    assert!(
        Command::new(if arm { "aarch64-linux-gnu-gcc" } else { "cc" })
            .args([
                "-O2",
                "-fPIC",
                "-fvisibility=hidden",
                "-Werror=frame-larger-than=1024",
                "-I../include",
                "-c",
                "src/hooks.c",
                "-o"
            ])
            .arg(&obj)
            .status()
            .unwrap()
            .success()
    );
    assert!(
        Command::new(if arm { "aarch64-linux-gnu-ar" } else { "ar" })
            .arg("crs")
            .arg(&lib)
            .arg(&obj)
            .status()
            .unwrap()
            .success()
    );
    println!("cargo:rustc-link-search=native={}", out.display());
    println!("cargo:rustc-link-lib=static=hooks");
    println!("cargo:rustc-link-lib=c");
    println!(
        "cargo:rustc-link-arg=-Wl,--version-script={}/exports.map",
        env::var("CARGO_MANIFEST_DIR").unwrap()
    );
    println!("cargo:rustc-link-arg=-Wl,-z,defs,-z,now,-z,relro");
    println!("cargo:rerun-if-changed=exports.map");
    println!("cargo:rerun-if-changed=src/hooks.c");
    println!("cargo:rerun-if-changed=../include/rupti.h");
}
