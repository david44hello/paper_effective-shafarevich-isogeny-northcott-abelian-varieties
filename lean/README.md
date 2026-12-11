# Lean 4 Formalization (`Shafarevich` & Isolated `Companion`)

Lean 4.35.0 (`Mathlib v4.35.0`) formalization for *"Effective Shafarevich, Isogeny, and
Unfixed-Conductor Northcott Bounds for Abelian Varieties"* (Dave Goel, v1.08, 22 pp.; Zenodo
Concept DOI `10.5281/zenodo.25061404`, v1.08 DOI `10.5281/zenodo.25061405`, Hexagon `2612.01092`).

## Scope

- **Two standalone unconditional Palomar Comparator targets** (`RegistryChallenge.lean` /
  `RegistrySolution.lean` / `comparator.json`, 52-line pure Mathlib challenge, zero external
  hypotheses, `"definition_names": []`):
  1. `Shafarevich.galois_trace_extension` — **Theorem 1.3(2) / Section 5** uniform `2`-adic Galois
     trace-separating intermediate field `L / K` of degree `< 2 ^ (2 * n^2)` with surjective
     restriction, open kernel containing `ker ρ ∩ ker σ`, and nonempty conjugation-stable
     trace-separating subset `C`.
  2. `Shafarevich.continuous_trace_separator` — **Theorem 1.3(2) / Section 5** topological-group
     open finite-index congruence of size `< 2 ^ (2 * n^2)` and trace-difference divisor `a ≠ 0`
     detecting differing traces via non-divisibility by `2 * a`.
- **Supporting unconditional companion library (`Shafarevich/`, outside `comparator.json`):**
  Nine additional unconditional counting estimates (**Lemmas 2.2(2), 2.4, 2.5, 6.1, 6.2(1)**)
  remain compiled and axiom-audited in `Shafarevich/`.
- **Isolated `UNREFEREED` companion** (`Companion.lean`, `Companion/ArithmeticInputs.lean`,
  `Companion/Chebotarev.lean`, NEVER imported by `Shafarevich.lean`, `RegistryChallenge.lean`, or
  `RegistrySolution.lean`): explicit named `Prop` interfaces (`StableHeightInput`,
  `GeneratingPointInput`, `ChebotarevInput`, zero Lean axioms) deriving `unfixed_count` and
  `separating_prime_of_input`.
- **Not formalized in Lean:** Main geometric abelian-variety theorems (**Theorems 1.1, 1.2, 1.3(1),
  full 1.4**), **Lemma 2.1**, **Lemma 2.2(1)**, **Corollary 2.3**, **Lemma 3.1**, **Proposition 3.2**,
  and **Lemma 6.2(2)**.
- **Axiom & `sorry` hygiene:** All `19` proof modules (`16` unconditional + `3` isolated companion)
  build with zero `sorry`, zero custom Lean axioms, and zero `native_decide`, depending strictly on
  `propext`, `Classical.choice`, and `Quot.sound`. `RegistryChallenge.lean` is statement-side
  Comparator scaffolding containing `2` deliberate `sorry` placeholders.

## How to Verify

From `lean/`:

```bash
bash scripts/check.sh          # builds library, solution & companion; runs hygiene & CLAIM_MAP audit
lake env lean PrintAxioms.lean # prints types & standard-only axiom reports for both compared targets
bash scripts/kernel_replay.sh  # replays all olean modules & 6 export checkers
```

See [WHAT_TO_READ.md](WHAT_TO_READ.md), [CLAIM_MAP.tsv](CLAIM_MAP.tsv), [PROOF_STEPS.tsv](PROOF_STEPS.tsv), [AUDIT.md](AUDIT.md), and [AUDIT_NOTES.md](AUDIT_NOTES.md) for full details.
