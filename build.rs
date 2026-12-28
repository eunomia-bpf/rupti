fn main() {
    if std::env::var_os("CARGO_FEATURE_C_ABI").is_some() {
        println!("cargo:rustc-link-lib=c");
        println!("cargo:rustc-link-lib=dl");
        println!("cargo:rustc-link-arg=-Wl,-soname,librupti.so,-z,defs,-z,now,-z,relro");
    }
}
