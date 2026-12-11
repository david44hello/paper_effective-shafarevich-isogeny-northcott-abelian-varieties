# Uniform 2-Adic Galois Trace Separator — Lean 4 Formalization

**Author:** Dave Goel  
**Paper version:** v1.08 (December 10, 2026)  
**Paper:** *Effective Shafarevich, Isogeny, and Unfixed-Conductor Northcott Bounds for Abelian Varieties* (22 pp.)  
**Paper DOI:** https://doi.org/10.5281/zenodo.25061404 (v1.08: https://doi.org/10.5281/zenodo.25061405)  
**Hexagon:** https://hexagonmath.org/2612.01092

## Scope of the Lean 4 Formalization

This branch carries the pure Apache-2.0 Lean 4.35.0 formalization of the unconditional uniform
`2`-adic Galois trace-separation theorem (**Theorem 1.3(2) / Section 5**) from *Effective
Shafarevich, Isogeny, and Unfixed-Conductor Northcott Bounds for Abelian Varieties* (`v1.08`),
together with supporting arithmetic counting modules under `lean/Shafarevich/` and an isolated
`UNREFEREED` companion (`lean/Companion/`; `19` zero-sorry proof modules total across `21` `.lean`
files):

- **Two standalone unconditional Palomar Comparator targets (`lean/RegistryChallenge.lean`, 52
  lines, pure Mathlib, zero external hypotheses, `"definition_names": []`, 2 deliberate
  statement-side `sorry` placeholders):**
  1. **`Shafarevich.galois_trace_extension`** (**Theorem 1.3(2) / Section 5**): given any two
     continuous integral `2`-adic representations `ρ, σ : Gal(E/K) →* GL_n(ℤ_2)` with differing
     traces, constructs a finite Galois intermediate field `L / K` of degree `< 2 ^ (2 * n^2)` with
     surjective restriction, kernel containing `ker ρ ∩ ker σ`, and a nonempty conjugation-stable
     trace-separating subset `C ⊆ Gal(L/K)`.
  2. **`Shafarevich.continuous_trace_separator`** (**Theorem 1.3(2) / Section 5**): the underlying
     topological-group theorem constructing an open normal finite-index congruence of size
     `< 2 ^ (2 * n^2)` and a nonzero `2`-adic trace-difference divisor `a` detecting differing
     traces via non-divisibility by `2 * a`.

- **Supporting unconditional companion library (`lean/Shafarevich/`, outside `comparator.json`):**
  Nine additional unconditional counting estimates (**Lemmas 2.2(2), 2.4, 2.5, 6.1, 6.2(1)** —
  projective Northcott, bad-reduction prime sets, non-abelian `1`-cocycle count, combinatorial
  seminorm single-point bound, and Minkowski discriminant-capped field counts) remain compiled and
  axiom-audited in `lean/Shafarevich/` outside `lean/comparator.json`.

- **Isolated `UNREFEREED` companion (`lean/Companion.lean`, `lean/Companion/ArithmeticInputs.lean`,
  `lean/Companion/Chebotarev.lean`; NEVER imported by `Shafarevich.lean`, `RegistryChallenge.lean`,
  or `RegistrySolution.lean`):**
  Records explicit named `Prop` interfaces (`StableHeightInput`, `GeneratingPointInput`,
  `ChebotarevInput`, zero Lean axioms) and derives `ShafarevichCompanion.unfixed_count` and
  `ShafarevichCompanion.separating_prime_of_input`.

All `19` proof modules build with **zero `sorry`, zero custom Lean axioms, and zero `native_decide`**,
depending strictly on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
`lean/RegistryChallenge.lean` is statement-side Comparator scaffolding containing two deliberate
`sorry` placeholders.

**Not formalized in Lean:** Main geometric abelian-variety theorems (**Theorems 1.1, 1.2, 1.3(1),
full 1.4**), **Lemma 2.1**, **Lemma 2.2(1)**, **Corollary 2.3**, **Lemma 3.1**, **Proposition 3.2**
(analytic Artin–Chebotarev), and **Lemma 6.2(2)**.

## What is in this repository

- `lean/` — Lean 4.35.0 library (`Shafarevich/`), isolated conditional companion (`Companion/`),
  standalone two-target Palomar challenge and solution (`RegistryChallenge.lean`,
  `RegistrySolution.lean`), `comparator.json`, `formalization.yaml`, `PrintAxioms.lean`, claim maps
  (`CLAIM_MAP.tsv`, `PROOF_STEPS.tsv`), audit files (`AUDIT.md`, `AUDIT_NOTES.md`), proof guide
  (`WHAT_TO_READ.md`), and verification scripts (`scripts/`).
- `.github/workflows/palomar-preflight.yml` — Palomar mechanical preflight workflow.
- `LICENSE`, `NOTICE` — Apache License, Version 2.0.

## License

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0. See `LICENSE` and `NOTICE`.
