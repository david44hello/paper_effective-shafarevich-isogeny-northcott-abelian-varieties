# What to Read — Proof Guide

This guide explains what `lean/` proves, how its Lean statements relate to the frozen `v1.08`
manuscript (*Effective Shafarevich, Isogeny, and Unfixed-Conductor Northcott Bounds for Abelian
Varieties*, Dave Goel, December 10, 2026, 22 pp.), and how the release is verified.

## 1. Standalone Compared Theorems (`RegistryChallenge.lean` / `RegistrySolution.lean`)

Both declarations in `comparator.json` are **100% unconditional**, checked with exact definition
matching (`"definition_names": []`), and depend strictly on Mathlib and Lean's three standard
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **`Shafarevich.galois_trace_extension`** (**Theorem 1.3(2) / Section 5 uniform `2`-adic Galois
   trace-separation theorem**, `thm:isogeny`, lines `635–644`, proved in `Shafarevich/GaloisTest.lean`
   via `TraceTest`, `Reduction`, `Separator`, `OpenKernel`):
   - Given any two continuous integral `2`-adic representations `ρ, σ : Gal(E/K) →* GL_n(ℤ_2)`
     with differing traces at some element, constructs a finite Galois intermediate field `L / K`
     of degree `< 2 ^ (2 * n^2)` (for `n = 2g`, `< 2 ^ (8 * g^2)`), surjective restriction map with
     open kernel containing `ker ρ ∩ ker σ`, and a nonempty conjugation-stable subset `C ⊆ Gal(L/K)`
     every lift of which has differing traces.
2. **`Shafarevich.continuous_trace_separator`** (**Theorem 1.3(2) / Section 5**, proved in
   `Shafarevich/TraceTest.lean`):
   - Constructs an open normal finite-index congruence `c : Con G` of size `< 2 ^ (2 * n^2)`, a
     nonzero `2`-adic trace-difference divisor `a : ℤ_[2]`, and a nonempty conjugation-stable
     subset `C ⊆ c.Quotient` detecting differing traces via `¬ 2 * a ∣ trace (ρ g) - trace (σ g)`.

## 2. Supporting Companion Library (`Shafarevich/`, outside `comparator.json`)

Nine additional unconditional counting estimates remain compiled and axiom-audited in
`lean/Shafarevich/` (outside `lean/comparator.json`):
- **Lemma 2.4 (`Northcott.lean`, `HeightBox.lean`):** `projective_northcott`, `projective_box_count`,
  `height_box`, `integral_box_count`.
- **Lemma 6.1 (`BadLoci.lean`):** `bad_reduction_sets`.
- **Lemma 2.5 (`Descent.lean`):** `cocycle_descent_count`.
- **Lemma 6.2(1) (`Grid.lean`):** `single_point_bound`.
- **Lemma 2.2(2) (`FieldCount.lean`, `FieldEnvelope.lean`):** `embedded_field_count`,
  `relative_field_count`.

## 3. Isolated `UNREFEREED` Companion (`Companion/`)

`Companion.lean`, `Companion/ArithmeticInputs.lean`, and `Companion/Chebotarev.lean` are **NEVER
imported** by `Shafarevich.lean`, `Shafarevich/*`, `RegistryChallenge.lean`, or
`RegistrySolution.lean`. They introduce zero Lean axioms; instead they define explicit named `Prop`
interfaces (`StableHeightInput`, `GeneratingPointInput`, `ChebotarevInput`) and derive
`ShafarevichCompanion.unfixed_count` and `ShafarevichCompanion.separating_prime_of_input`.

## 4. Not Formalized

Recorded honestly in `CLAIM_MAP.tsv`:
- **Theorems 1.1, 1.2, 1.3(1), full 1.4**;
- **Lemma 2.1 & Corollary 2.3** (Faltings-height normalization and base-change stable height);
- **Lemma 2.2(1)** (Hensel local-different discriminant cap from a ramification locus `T`);
- **Lemma 3.1 & Proposition 3.2** (non-abelian Artin–GRH and explicit `C^1`-weighted Artin–Chebotarev);
- Brauer–Nesbitt / Faltings passage from non-isogeny to trace discrepancy and **Lemma 6.2(2)**.

## 5. Verification

Run `bash scripts/check.sh`, `lake env lean PrintAxioms.lean`, `bash scripts/kernel_replay.sh`,
and `lake comparator --config=comparator.json` with pinned Lean and Mathlib `v4.35.0`. All `18`
library `.lean` files (`Shafarevich.lean`, `14` `Shafarevich/*`, `Companion.lean`, `2` `Companion/*`)
are byte-identical to `v2.01`; `v2.02` focuses `RegistryChallenge.lean`, `RegistrySolution.lean`,
and `comparator.json` strictly on the two uniform `2`-adic trace-separator theorems.
