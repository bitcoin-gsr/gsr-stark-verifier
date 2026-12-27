fn main() {
    for path in std::env::args().skip(1) {
        let input = std::fs::read(&path).expect("read");
        match bridge_core::journal(&input) {
            Ok(pi) => println!("{} {}", pi.iter().map(|b| format!("{b:02x}")).collect::<String>(), path),
            Err(r) => println!("rejected: {} {}", r.0, path),
        }
    }
}
