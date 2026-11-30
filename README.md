# The pebbling number of the Lemke square is at most 94

This repository accompanies a Lean-verified proof that

> π(*L*□*L*) ≤ 94,

where *L* is the eight-vertex Lemke graph and □ is the Cartesian product. The previous best published bound is π(*L*□*L*) ≤ 96, due to Flocco, Pulaj, and Yerger, *Discrete Applied Mathematics* 347 (2024), 155–174 ([doi:10.1016/j.dam.2023.12.022](https://doi.org/10.1016/j.dam.2023.12.022), [arXiv:2312.12618](https://arxiv.org/abs/2312.12618)). Graham's conjecture would require π(*L*□*L*) ≤ 64.

The main theorem is `Pebbling.lemke_square_le_94`. It has been checked by the Lean 4 kernel (no `sorry`, no `native_decide`) and independently rechecked by a Rust certificate verifier that uses exact 128-bit integer arithmetic.

The preprint is in [`paper/lemke-square-le-94.pdf`](paper/lemke-square-le-94.pdf) ([LaTeX source](paper/lemke-square-le-94.tex)).

## Author

Landon Hugh Nobles  
Independent researcher  
ORCID: [0009-0001-4884-2499](https://orcid.org/0009-0001-4884-2499)

## Repository layout

- `paper/` — preprint (PDF, TeX, bibliography, markdown review copy)
- `lean/` — Lean 4.33.1 development (core library only; no Mathlib)
- `certs/` — Weight Function Lemma certificates
- `certs-bnb/` — branch-and-bound certificates, including `LxL_root_0_0_T94.txt.gz`
- `checker/` — Rust crate `pebbling-rs`, including `bnb-verify`

## How to check the certificates (Rust)

The `(0,0)` certificate for the bound 94 is stored compressed. Decompress it, then build and run the verifier:

```sh
gunzip -k certs-bnb/LxL_root_0_0_T94.txt.gz
cd checker
cargo run --release -- bnb-verify ../certs-bnb/LxL_root_0_0_T94.txt
```

A successful run prints `VALID`. The same command checks the smaller certificates `LxL_root_0_0_T95.txt`, `LxL_root_0_7_T91.txt`, and `LxL_root_7_7_T87.txt` in `certs-bnb/` (those are already uncompressed). The checker uses 128-bit integer arithmetic and has no external crate dependencies.

## How to check the Lean proof

The formalization targets Lean 4.33.1 (see `lean/proj/lean-toolchain`) and uses the core library only. Install that toolchain with [elan](https://github.com/leanprover/elan), then from `lean/proj` run:

```sh
lake build
```

The main theorem is `Pebbling.lemke_square_le_94` in `lean/proj/LemkeSquare/All94.lean`. The large `(0,0)` certificate is split across generated `R94_*.lean` modules, which can be regenerated from `certs-bnb/LxL_root_0_0_T94.txt.gz` by `lean/gen_bnb2_chunks.py` if needed. Checking the full development takes substantial memory (several gigabytes) and some time; the kernel uses `decide +kernel` only, with no `sorry` and no `native_decide`. `#print axioms` reports only `propext`, `Classical.choice`, and `Quot.sound`.

## Licenses

- Paper, Lean proofs, and certificates: [CC BY 4.0](LICENSE-CC-BY-4.0)
- Rust checker: [MIT License](LICENSE-MIT)

## Citation

Cite this work as:

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24687849.svg)](https://doi.org/10.5281/zenodo.24687849)

Nobles, L. H. (2026). The pebbling number of the Lemke square is at most 94. Zenodo. https://doi.org/10.5281/zenodo.24687849

```bibtex
@misc{nobles2026lemke,
  author = {Nobles, Landon Hugh},
  title  = {The pebbling number of the {Lemke} square is at most 94},
  year   = {2026},
  doi    = {10.5281/zenodo.24687849},
  url    = {https://doi.org/10.5281/zenodo.24687849},
  note   = {Concept DOI (all versions). Version v1.0 is 10.5281/zenodo.24687850.}
}
```

## Acknowledgments

The author used AI assistants (large language models) throughout this project: to write and optimize search code, to write the Rust verifier, to engineer the Lean formalization, and to help draft the text. The AI assistants did not serve as a source of mathematical truth. Every mathematical claim has been checked by the Lean 4 kernel and independently rechecked by the Rust verifier. The author directed the project, chose the methods, and takes responsibility for the results.
