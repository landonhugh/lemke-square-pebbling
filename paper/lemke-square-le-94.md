# The pebbling number of the Lemke square is at most 94

Landon Hugh Nobles  
Independent researcher  
ORCID: 0009-0001-4884-2499

30 November 2026

This is a markdown review copy of `lemke-square-le-94.tex`. The compiled PDF is the version intended for posting.

## Abstract

We prove that the pebbling number of the Cartesian square of the eight-vertex Lemke graph satisfies π(*L*□*L*) ≤ 94. This improves the bound π(*L*□*L*) ≤ 96 of Flocco, Pulaj, and Yerger (2024). The argument is a branch-and-bound certificate built from the Weight Function Lemma together with a family of monotone partial-strategy cuts. The resulting proof has been checked by the Lean 4 kernel (theorem `Pebbling.lemke_square_le_94`, with no `sorry` and no `native_decide`) and independently rechecked by a Rust verifier that uses exact integer arithmetic. Graham's conjecture would require π(*L*□*L*) ≤ 64.

## 1. Introduction

A *pebbling move* on a connected undirected graph *G* consists of removing two pebbles from a vertex and placing one pebble on an adjacent vertex. The *pebbling number* π(*G*) is the least integer *t* such that, from every configuration of *t* pebbles on *V*(*G*) and every target ("root") vertex *r*, some sequence of pebbling moves places a pebble on *r*. Always π(*G*) ≥ |*V*(*G*)|. The subject begins with Chung (1989); see Hurlbert (1999) for a survey. Deciding solvability of a configuration is NP-complete (Watson 2005), and deciding whether π(*G*) ≤ *k* is Π₂ᴾ-complete (Clark and Milans 2006).

Graham's conjecture, recorded by Chung (1989), asserts that π(*G*□*H*) ≤ π(*G*) π(*H*) for all graphs *G* and *H*. The eight-vertex *Lemke graph* *L* is Class 0, so π(*L*) = 8, but it fails the two-pebbling property. Cartesian products of Lemke graphs are widely regarded as the most plausible source of a counterexample, if one exists. In particular, Graham's conjecture would imply π(*L*□*L*) ≤ 64, and combined with the trivial lower bound this would mean that *L*□*L* is Class 0.

The previous best published upper bound on the square is π(*L*□*L*) ≤ 96, due to Flocco, Pulaj, and Yerger (2024), who automated the generation of tree-strategy weight functions and produced verifiable certificates. A later bilevel-programming approach of Pulaj, Wood, and Yerger (2024) shows that products of eight-vertex Lemke graphs are consistent with Graham's conjecture when pebbles are restricted to a support of size at most four; that paper does not give an unrestricted bound on π(*L*□*L*).

The present paper removes two pebbles from the published bound.

**Theorem 1.** π(*L*□*L*) ≤ 94.

The proof is a machine-checked certificate argument, described in Sections 3 and 4. The formal Lean development and the independent Rust checker, together with the certificates, are available at https://github.com/landonhugh/lemke-square-pebbling.

## 2. Preliminaries

We use the vertex labelling of Flocco, Pulaj, and Yerger (2024). The Lemke graph *L* has vertices {0, 1, …, 7} and edges

> 01, 02, 13, 24, 25, 26, 34, 35, 36, 37, 47, 57, 67.

The Cartesian product *L*□*L* has 64 vertices, which we identify with pairs (*a*, *b*) ∈ {0, …, 7}² and encode as 8*a* + *b*. A *configuration* is a function *C* : *V*(*L*□*L*) → ℕ. It is *r*-solvable if a pebble can be placed on the root *r* by a sequence of pebbling moves (including the case *C*(*r*) ≥ 1). The pebbling number is the least *t* such that every configuration of size at least *t* is *r*-solvable for every root *r*.

The main analytic tool is the Weight Function Lemma of Hurlbert (2017). In the parent-map form used here, a *tree strategy* rooted at *r* is a parent function together with a nonnegative weight vector *w* satisfying *w*(*r*) = 0 and the usual doubling relation along tree edges. If *C* is *r*-unsolvable, then *w* · *C* ≤ *w* · **1** on the support of the strategy. A finite set of strategies therefore yields a linear relaxation: every unsolvable configuration satisfies a system of linear inequalities, so an upper bound on π(*L*□*L*, *r*) follows from a bound on the maximum of |*C*| over that polyhedron, together with the trivial vertex caps *C*(*v*) ≤ 2^{*d*(*v*)} − 1 (a single-vertex "tower" at *v* of height 2^{*d*(*v*)} is *r*-solvable).

## 3. Method

Plain weight-function linear programming is not enough to reach 94 at the root (0,0). Column generation over tree strategies produces an exact LP value of 95 at (0,0), attained by a solvable configuration (forty-nine pebbles at (7,7) together with forty-six singletons). Thus the Weight Function Lemma alone cannot improve on π(*L*□*L*, (0,0)) ≤ 96.

To cut below this barrier we use *partial-strategy cuts*. If a small configuration *q* is *r*-solvable—witnessed by an explicit, replayable list of pebbling moves—then monotonicity implies that every *C* ≥ *q* (pointwise) is *r*-solvable. Each such *q* therefore excludes an orthant of the configuration space. The automorphisms of *L*□*L* that fix the root produce additional cuts. For the root (0,0), one generating cut is the configuration with 48 pebbles at (7,7) and one pebble each at (3,7), (6,1), (7,1) and (7,3); an explicit 45-move sequence reaches (0,0).

A branch-and-bound tree then splits each cut into disjoint child boxes of the form *C*(*vⱼ*) ≤ *qⱼ* − 1 together with *C*(*vᵢ*) ≥ *qᵢ* for *i* < *j*. Each leaf box is closed by an exact dual certificate: integer multipliers (*Y*, *Z*, *S*) and a scale *K* = 2⁵² such that a nonnegative combination of the weight rows and the box bounds dominates *K* pointwise, while the same combination of the objective data is strictly less than *K* · *T*. Floating-point LP solutions are rounded in the safe direction and then checked in exact integer arithmetic.

The bottleneck root is (0,0). Its certificate (file `LxL_root_0_0_T94`) has 34,095 nodes, of which 22,799 are LP leaves and 11,296 are partial-strategy cut nodes, using 213 base cuts and their symmetric images. The worst leaf bound is 93.999896 < 94. The roots (0,7) and (7,7) were already settled below 94 by smaller certificates, at 91 and 87 respectively. Every other root has a Weight Function Lemma certificate with bound at most 93.

| Root | Previous bound | New bound | Method |
|---|---:|---:|---|
| (0,0) | 96 | 94 | branch and bound |
| (0,7) | 92 | 91 | branch and bound |
| (7,7) | 88 | 87 | branch and bound |
| all other roots | ≤ 77 | ≤ 93 | WFL |

For (0,0), (0,7) and (7,7), the previous column is the corresponding bound of Flocco, Pulaj, and Yerger (2024). The ≤ 77 entry is from our own Weight Function Lemma certificates, not from that paper. The WFL bound of 93 in the last row is more than strong enough for Theorem 1; many of those roots have substantially tighter certificates.

## 4. Machine-checked verification

Two independent checkers confirm the certificates.

**Lean 4.** The development targets Lean 4.33.1 and uses the core library only (no Mathlib). The soundness of the certificate format—including the Weight Function Lemma, monotonicity of solvability, the branch-and-bound splitting rule, and the exact dual test—is proved in Lean. The concrete certificates are then consumed by kernel reduction via `decide +kernel`. There is no `sorry` and no `native_decide`. The statement of the main theorem is

```
Pebbling.lemke_square_le_94 :
  ∀ r, r < 64 → ∀ c : Nat → Nat, 94 ≤ sumTo 64 c → Solvable lsqAdj r c.
```

The `#print axioms` command reports only `propext`, `Classical.choice` and `Quot.sound`, the standard Lean axioms. For the large (0,0) certificate, weight rows are validated once and leaves refer to them by index (`BnB2.lean`); the 22,799 leaves are split across 313 chunk modules and reassembled by proved `split_good` composition.

**Rust checker.** A separate verifier, `pebbling bnb-verify`, rechecks every weight-function row, every recorded pebbling move, tree coverage, and every leaf inequality in 128-bit integer arithmetic. It accepts the committed certificates and rejects each of five tamper tests (an edited cut, a lowered target, a broken weight row, a deleted move, and a reduced dual entry).

## 5. Remarks

**Certificates of Flocco, Pulaj and Yerger.** Our proof does not use any certificate file from Flocco, Pulaj, and Yerger (2024). As a side observation, we audited the strategy files in their public repository that support Table 3 of that paper: of 618 files covering 43 roots, 239 fail a basic validity test (the associated weight must vanish at the root, and *w* · *C* ≤ *w* · **1** must hold for every single-vertex tower configuration that is provably solvable). The eight diagonal roots (*r*, *r*) are unaffected, and an LP over those strategies reproduces their (0,0) and (7,7) values. Several off-diagonal "64" entries in Table 3 appear to rest on invalid strategies. This does not disturb their published bound π(*L*□*L*) ≤ 96, which is witnessed at (0,0) by valid diagonal strategies; it does mean that some tighter per-root claims in that table should be treated with care.

**Lower bounds.** The trivial bound π(*L*□*L*) ≥ 64 is immediate. A local search with an exact solvability oracle, run on five roots, found no unsolvable configuration larger than 63 pebbles. This suggests that π(*L*□*L*) may equal 64, but we do not prove a lower bound beyond 64; closing the gap between 64 and 94 remains open.

**Related work on restricted supports.** Pulaj, Wood, and Yerger (2024) prove that all products of eight-vertex Lemke graphs obey Graham's conjecture under the additional hypothesis that the configuration is supported on at most four vertices. The certificates of the present paper apply to unrestricted configurations.

## Acknowledgments

The author used AI assistants (large language models) throughout this project: to write and optimize the Python and Rust search code that generates the branch-and-bound certificates and partial-strategy cuts, to write the independent Rust certificate verifier, to engineer the Lean 4 formalization and the generated proof modules, and to help draft this text. The AI assistants did not serve as a source of mathematical truth. Every mathematical claim in this paper has been checked by the Lean 4 kernel, and the certificates were independently rechecked by the Rust verifier described in Section 4. The author directed the project, chose the methods, and takes responsibility for the results. The author is an independent researcher.

The formal proofs, certificates, and checker are released with this paper. The text, Lean proofs, and certificates are licensed under Creative Commons Attribution 4.0 International (CC BY 4.0). The Rust checker is licensed under the MIT License.

## References

Fan R. K. Chung. Pebbling in hypercubes. *SIAM Journal on Discrete Mathematics*, 2(4):467–472, 1989. doi:10.1137/0402041.

Bryan Clark and Kevin Milans. The complexity of graph pebbling. *SIAM Journal on Discrete Mathematics*, 20(3):769–798, 2006. doi:10.1137/050636218.

Dominic Flocco, Jonad Pulaj, and Carl Yerger. Automating weight function generation in graph pebbling. *Discrete Applied Mathematics*, 347:155–174, 2024. doi:10.1016/j.dam.2023.12.022. arXiv:2312.12618.

Glenn Hurlbert. A survey of graph pebbling. *Congressus Numerantium*, 139:41–64, 1999.

Glenn Hurlbert. The Weight Function Lemma for graph pebbling. *Journal of Combinatorial Optimization*, 34(2):343–361, 2017. doi:10.1007/s10878-016-9993-z.

Jonad Pulaj, Kenan Wood, and Carl Yerger. Bilevel programming for pebbling numbers of Lemke graph products, 2024. arXiv:2411.19314v1, 28 November 2024.

Nathanial Watson. The complexity of pebbling and cover pebbling, 2005. arXiv:math/0503511.
