fn main() {
    println!("cargo:rustc-link-lib=c");
    println!("cargo:rustc-link-arg=-Wl,-z,defs,-z,now,-z,relro");
}
