# pebbling-rs

A standalone Rust crate (zero dependencies) for exact graph-pebbling solvability and certificate checking on the Lemke square *L*□*L*.

The command used to independently recheck the bound π(*L*□*L*) ≤ 94 is:

```sh
cargo run --release -- bnb-verify path/to/LxL_root_0_0_T94.txt
```

A successful check prints `VALID`. The verifier uses 128-bit integer arithmetic. See the [repository README](../README.md) for decompression of `certs-bnb/LxL_root_0_0_T94.txt.gz`, the Lean development, and licensing (MIT for this crate).

This crate is research software. It is not published to crates.io (`publish = false`).
