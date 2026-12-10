# What to Read — Proof Guide

This guide explains what `lean/` proves, how its Lean statements relate to the frozen `v1.08`
manuscript (*Effective Shafarevich, Isogeny, and Unfixed-Conductor Northcott Bounds for Abelian
Varieties*, Dave Goel, December 10, 2026, 22 pp.), and how the release is verified.

## 1. Standalone Compared Theorems (`RegistryChallenge.lean` / `RegistrySolution.lean`)

All `11` declarations in `comparator.json` are **100% unconditional**, checked with exact
definition matching (`"definition_names": []`), and depend strictly on Mathlib and Lean's three
standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **`Shafarevich.galois_trace_extension`** &
2. **`Shafarevich.continuous_trace_separator`** (**Theorem 1.3(2) / Section 5 intrinsic `2`-adic
   trace-separation engine**, `thm:isogeny`, lines `635–644`, proved in `Shafarevich/GaloisTest.lean`
   and `Shafarevich/TraceTest.lean` via `Reduction`, `Separator`, `OpenKernel`):
   - Given any two continuous integral `2`-adic representations `ρ, σ : Gal(E/K) →* GL_n(ℤ_2)`
     with differing traces at some element, constructs a finite Galois intermediate field `L / K`
     of degree `< 2 ^ (2 * n^2)` (for `n = 2g`, `< 2 ^ (8 * g^2)`), surjective restriction map with
     open kernel containing `ker ρ ∩ ker σ`, and a nonempty conjugation-stable subset `C ⊆ Gal(L/K)`
     every lift of which has differing traces.
3. **`Shafarevich.projective_northcott`**,
4. **`Shafarevich.projective_box_count`**,
5. **`Shafarevich.height_box`**, &
6. **`Shafarevich.integral_box_count`** (**Lemma 2.4 complete**, `lem:northcott-PN`, lines
   `451–456`, proved in `Shafarevich/Northcott.lean` and `Shafarevich/HeightBox.lean`):
   - Proves the explicit projective Northcott count `≤ exp (2 * N * d^2 * (H + 3))` on `ℙ^N(K)` for
     `N ≥ 1`, `H ≥ 1`, via an explicit multiplicative height-box count, common integer denominator
     + archimedean conjugate box, and residue-separated integral box count.
7. **`Shafarevich.bad_reduction_sets`** (**Lemma 6.1 complete**, `lem:bad-sets`, lines `673–678`,
   proved in `Shafarevich/BadLoci.lean` via `Tuples`, `PrimeSets`):
   - For any number field `K` of degree `d` and `X ≥ 0`, bounds the number of finite sets of finite
     places of `K` with summed log prime norm `≤ X` by `≤ 2^d * exp (2 * X)`.
8. **`Shafarevich.cocycle_descent_count`** (**Lemma 2.5 algebraic `1`-cocycle core**,
   `lem:galois-descent`, lines `469–475`, proved in `Shafarevich/Descent.lean`):
   - For a finite coefficient group `T` of order `B` and a finite-index subgroup `N ≤ G` of index
     `m` acting trivially, proves that the number of `1`-cocycles whose restricted kernel belongs to
     a prescribed family of `k` subgroups is at most `k * B ^ (m + B)`.
9. **`Shafarevich.single_point_bound`** (**Lemma 6.2(1) combinatorial seminorm core**,
   `lem:single-gen`, lines `686–692`, proved in `Shafarevich/Grid.lean`):
   - In a seminormed additive group with `s` additive maps into `ℚ`-vector spaces each detecting a
     point of norm `≤ H`, produces an integral combination with coefficients in `[0, s]` detected by
     all `s` maps with norm `≤ s^2 * H` (squaring yields the `g^4` height factor).
10. **`Shafarevich.embedded_field_count`** &
11. **`Shafarevich.relative_field_count`** (**Lemma 2.2(2) Minkowski discriminant-capped field
    count**, `lem:minkowski-fields`, lines `380–397`, proved in `Shafarevich/FieldCount.lean` and
    `Shafarevich/FieldEnvelope.lean`):
    - Bounds embedded `ℚ`-subfields of degree `≤ D` and `|discr F| ≤ Δ` via Minkowski's theorem, and
      bounds relative intermediate fields `F / K` of degree `≤ M` and `log |discr F| ≤ L` by
      `≤ exp (2 * D^3 * (L + 3))` where `D = M * [K : ℚ]`.

## 2. Isolated `UNREFEREED` Companion (`Companion/`)

`Companion.lean`, `Companion/ArithmeticInputs.lean`, and `Companion/Chebotarev.lean` are **NEVER
imported** by `Shafarevich.lean`, `Shafarevich/*`, `RegistryChallenge.lean`, or
`RegistrySolution.lean`. They introduce zero Lean axioms; instead they define explicit named `Prop`
interfaces (`StableHeightInput`, `GeneratingPointInput`, `ChebotarevInput`) and derive:
- `ShafarevichCompanion.unfixed_count` (combining `GeneratingPointInput` + fixed-locus bound with
  `bad_reduction_sets`);
- `ShafarevichCompanion.separating_prime_of_input` (combining `ChebotarevInput` with
  `continuous_trace_separator` to obtain the exact all-dimensions cutoff
  `200 * c_Ch * g^4 * 2^(16 * g^2) * B^2`).

## 3. Not Formalized

Recorded honestly in `CLAIM_MAP.tsv`:
- **Theorems 1.1, 1.2, 1.3(1), full 1.4** (geometric polarized/unpolarized Shafarevich bounds,
  Gaudron–Rémond minimal isogeny degrees and `End_K(A)` bases, full geometric unfixed-`S` Northcott);
- **Lemma 2.1 & Corollary 2.3** (Faltings-height normalization bridge and base-change stable height);
- **Lemma 2.2(1)** (Hensel local-different discriminant cap from a ramification locus `T`);
- **Lemma 3.1 & Proposition 3.2** (non-abelian Artin–GRH and explicit `C^1`-weighted Artin–Chebotarev);
- Passage from non-isogeny to a trace discrepancy (Brauer–Nesbitt / Faltings) and Poincaré complete
  reducibility / Minkowski regulator `r`-tuple reduction (**Lemma 6.2(2)**).

## 4. Verification

Pending independent statement audit and cold verification receipts (`scripts/check.sh`,
`PrintAxioms.lean`, `scripts/kernel_replay.sh` + standalone `nanoda 0.4.32`, and sandboxed
`bwrap` `lake comparator`).
