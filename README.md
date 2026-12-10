# Intrinsic 2-Adic Trace Separation and Quantitative Arithmetic Counting Engines — Lean 4 Formalization

**Author:** Dave Goel  
**Paper version:** v1.08 (December 10, 2026)  
**Paper:** *Effective Shafarevich, Isogeny, and Unfixed-Conductor Northcott Bounds for Abelian Varieties* (22 pp.)  
**Paper DOI:** https://doi.org/10.5281/zenodo.25061404 (v1.08: https://doi.org/10.5281/zenodo.25061405)  
**Hexagon:** https://hexagonmath.org/2612.01092

## Scope of the Lean 4 Formalization

This branch carries the pure Apache-2.0 Lean 4.35.0 formalization of the unconditional `2`-adic
Galois trace-separation and quantitative arithmetic counting engines of *Effective Shafarevich,
Isogeny, and Unfixed-Conductor Northcott Bounds for Abelian Varieties* (`v1.08`), built across `14`
unconditional modules under `lean/Shafarevich/` plus root `lean/Shafarevich.lean` and
`lean/RegistrySolution.lean`, together with an isolated `UNREFEREED` companion (`lean/Companion.lean`
and `2` `lean/Companion/*` modules; `19` zero-sorry proof modules total across `21` `.lean` files):

- **Eleven standalone unconditional Palomar Comparator targets (`lean/RegistryChallenge.lean`, 167
  lines, pure Mathlib, zero external hypotheses, `"definition_names": []`, 11 deliberate
  statement-side `sorry` placeholders):**
  1. **`Shafarevich.galois_trace_extension`** & **`Shafarevich.continuous_trace_separator`**
     (**Theorem 1.3(2) / Section 5**): intrinsic mod-`2` Galois image algebra producing a finite
     Galois intermediate field `L / K` of degree `< 2 ^ (2 * n^2)` with open kernel and nonempty
     conjugation-stable trace-separating class `C`.
  2. **`Shafarevich.projective_northcott`**, **`Shafarevich.projective_box_count`**,
     **`Shafarevich.height_box`**, & **`Shafarevich.integral_box_count`** (**Lemma 2.4 complete**):
     explicit projective Northcott count `≤ exp (2 * N * d^2 * (H + 3))` on `ℙ^N(K)`.
  3. **`Shafarevich.bad_reduction_sets`** (**Lemma 6.1 complete**): bad-reduction prime-set count
     `≤ 2^d * exp (2 * X)`.
  4. **`Shafarevich.cocycle_descent_count`** (**Lemma 2.5 core**): non-abelian `1`-cocycle count
     `≤ k * B ^ (m + B)`.
  5. **`Shafarevich.single_point_bound`** (**Lemma 6.2(1) core**): combinatorial seminorm
     single-point bound `≤ s^2 * H`.
  6. **`Shafarevich.embedded_field_count`** & **`Shafarevich.relative_field_count`** (**Lemma 2.2(2)
     core**): Minkowski discriminant-capped relative field count `≤ exp (2 * D^3 * (L + 3))`.

- **Isolated `UNREFEREED` companion (`lean/Companion.lean`, `lean/Companion/ArithmeticInputs.lean`,
  `lean/Companion/Chebotarev.lean`; NEVER imported by `Shafarevich.lean`, `RegistryChallenge.lean`,
  or `RegistrySolution.lean`):**
  - Records explicit named `Prop` interfaces (`StableHeightInput`, `GeneratingPointInput`,
    `ChebotarevInput`, zero Lean axioms) and proves `ShafarevichCompanion.unfixed_count` and
    `ShafarevichCompanion.separating_prime_of_input` (exact all-dimensions cutoff
    `200 * c_Ch * g^4 * 2^(16 * g^2) * B^2`).

All `19` proof modules build with **zero `sorry`, zero custom Lean axioms, and zero `native_decide`**,
depending strictly on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
`lean/RegistryChallenge.lean` is statement-side Comparator scaffolding containing eleven deliberate
`sorry` placeholders.

**Not formalized in Lean:** Main geometric abelian-variety theorems (**Theorems 1.1, 1.2, 1.3(1),
full 1.4**), **Lemma 2.1**, **Lemma 2.2(1)** (local-different discriminant cap from a ramification
locus `T`), **Corollary 2.3**, **Lemma 3.1**, **Proposition 3.2** (analytic Artin–Chebotarev), and
**Lemma 6.2(2)**.

## What is in this repository

- `lean/` — Lean 4.35.0 library (`Shafarevich/`), isolated conditional companion (`Companion/`),
  standalone Palomar challenge and solution (`RegistryChallenge.lean`, `RegistrySolution.lean`),
  `comparator.json`, `formalization.yaml`, `PrintAxioms.lean`, claim maps (`CLAIM_MAP.tsv`,
  `PROOF_STEPS.tsv`), audit files (`AUDIT.md`, `AUDIT_NOTES.md`), proof guide (`WHAT_TO_READ.md`),
  and verification scripts (`scripts/`).
- `.github/workflows/palomar-preflight.yml` — Palomar mechanical preflight workflow.
- `LICENSE`, `NOTICE` — Apache License, Version 2.0.

## License

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0. See `LICENSE` and `NOTICE`.
