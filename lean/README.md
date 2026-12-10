# Lean 4 Formalization (`Shafarevich` & Isolated `Companion`)

Lean 4.35.0 (`Mathlib v4.35.0`) formalization for *"Effective Shafarevich, Isogeny, and
Unfixed-Conductor Northcott Bounds for Abelian Varieties"* (Dave Goel, v1.08, 22 pp.; Zenodo
Concept DOI `10.5281/zenodo.25061404`, v1.08 DOI `10.5281/zenodo.25061405`, Hexagon `2612.01092`).

## Scope

- **Eleven standalone unconditional Palomar Comparator targets** (`RegistryChallenge.lean` /
  `RegistrySolution.lean` / `comparator.json`, 167-line pure Mathlib challenge, zero external
  hypotheses, `"definition_names": []`):
  1. `Shafarevich.galois_trace_extension` &
  2. `Shafarevich.continuous_trace_separator` — **Theorem 1.3(2) / Section 5** intrinsic `2`-adic
     mod-`2` image algebra yielding a finite Galois intermediate field of degree `< 2 ^ (2 * n^2)`
     with open kernel and conjugation-stable trace-separating subset.
  3. `Shafarevich.projective_northcott`,
  4. `Shafarevich.projective_box_count`,
  5. `Shafarevich.height_box`, &
  6. `Shafarevich.integral_box_count` — **Lemma 2.4 complete** explicit projective Northcott count
     `≤ exp (2 * N * d^2 * (H + 3))` on `ℙ^N(K)`.
  7. `Shafarevich.bad_reduction_sets` — **Lemma 6.1 complete** bad-reduction prime-set count
     `≤ 2^d * exp (2 * X)`.
  8. `Shafarevich.cocycle_descent_count` — **Lemma 2.5** non-abelian `1`-cocycle count
     `≤ k * B ^ (m + B)`.
  9. `Shafarevich.single_point_bound` — **Lemma 6.2(1)** combinatorial seminorm single-point bound
     `≤ s^2 * H`.
  10. `Shafarevich.embedded_field_count` &
  11. `Shafarevich.relative_field_count` — **Lemma 2.2(2)** Minkowski discriminant-capped number
      field count `≤ exp (2 * D^3 * (L + 3))`.
- **Isolated `UNREFEREED` companion** (`Companion.lean`, `Companion/ArithmeticInputs.lean`,
  `Companion/Chebotarev.lean`, NEVER imported by `Shafarevich.lean`, `RegistryChallenge.lean`, or
  `RegistrySolution.lean`): explicit named `Prop` interfaces (`StableHeightInput`,
  `GeneratingPointInput`, `ChebotarevInput`, zero Lean axioms) deriving `unfixed_count` and
  `separating_prime_of_input` (exact factor `200 * c_Ch * g^4 * 2^(16 * g^2) * B^2`).
- **Not formalized in Lean:** Main geometric abelian-variety theorems (**Theorems 1.1, 1.2, 1.3(1),
  full 1.4**), **Lemma 2.1**, **Lemma 2.2(1)**, **Corollary 2.3**, **Lemma 3.1**, **Proposition 3.2**,
  and **Lemma 6.2(2)**.
- **Axiom & `sorry` hygiene:** All `19` proof modules (`16` unconditional + `3` isolated companion)
  build with zero `sorry`, zero custom Lean axioms, and zero `native_decide`, depending strictly on
  `propext`, `Classical.choice`, and `Quot.sound`. `RegistryChallenge.lean` is statement-side
  Comparator scaffolding containing `11` deliberate `sorry` placeholders.

## How to Verify

From `lean/`:

```bash
bash scripts/check.sh          # builds library, solution & companion; runs hygiene & CLAIM_MAP audit
lake env lean PrintAxioms.lean # prints types & standard-only axiom reports for all 11 targets
bash scripts/kernel_replay.sh  # replays all olean modules & 6 export checkers
```

See [WHAT_TO_READ.md](WHAT_TO_READ.md), [CLAIM_MAP.tsv](CLAIM_MAP.tsv), [PROOF_STEPS.tsv](PROOF_STEPS.tsv), [AUDIT.md](AUDIT.md), and [AUDIT_NOTES.md](AUDIT_NOTES.md) for full details.
