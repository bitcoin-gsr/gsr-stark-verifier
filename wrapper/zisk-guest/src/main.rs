//! gsr-bridge/v1 transition guest for ZisK. Input: one batch (`bridge_core::parse`). Public output: pi, the 32
//! bytes whose SHA-256 the settle leaf hands to the verifier. An invalid batch panics: no proof exists for it.
#![no_main]

ziskos::entrypoint!(main);

fn main() {
    let input = ziskos::io::read_slice();
    let pi = bridge_core::journal(&input).unwrap_or_else(|r| panic!("rejected: {}", r.0));
    ziskos::io::commit_slice(&pi);
}
