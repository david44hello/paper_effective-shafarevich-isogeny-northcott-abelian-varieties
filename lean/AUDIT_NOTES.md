# Audit Notes (Paper v1.08)

## Frozen Manuscript Reference

All theorem numbers, labels, and line ranges in `CLAIM_MAP.tsv` refer to the frozen `v1.08`
LaTeX source of *Effective Shafarevich, Isogeny, and Unfixed-Conductor Northcott Bounds for
Abelian Varieties* (Dave Goel, December 10, 2026, 22 pp.; Zenodo Concept DOI
`10.5281/zenodo.25061404`, v1.08 DOI `10.5281/zenodo.25061405`, Hexagon `2612.01092`):

| File | MD5 |
| --- | --- |
| `Goel_Effective_Shafarevich_Isogeny_Northcott_Abelian_Varieties_v1.08.tex` | `2de48a5d6949de97dc193d2f66c9f525` |
| `Goel_Effective_Shafarevich_Isogeny_Northcott_Abelian_Varieties_v1.08.pdf` | `a449958d615dfb54b71d3d5e8cf88254` |

## External Inputs & Scope Caveats

1. **Focused 100% Unconditional Palomar Comparator Slate (2 uniform 2-adic trace-separator targets, ZERO custom Lean axioms, ZERO external hypotheses in Comparator):**
   Both standalone Palomar Comparator targets in `lean/RegistryChallenge.lean` (`52` lines, pure
   Mathlib, `"definition_names": []`, `Shafarevich.galois_trace_extension` and
   `Shafarevich.continuous_trace_separator`) and all `14` modules under `lean/Shafarevich/` plus
   root `lean/Shafarevich.lean` and `lean/RegistrySolution.lean` (`16` unconditional zero-sorry
   proof modules) are **100% unconditional**, depending strictly on Mathlib and Lean's three
   standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Nine supporting counting estimates
   remain compiled and audited in `lean/Shafarevich/` outside `lean/comparator.json`.
2. **Isolated `UNREFEREED` Companion (`Companion.lean`, `Companion/ArithmeticInputs.lean`, `Companion/Chebotarev.lean`):**
   - **NEVER imported** by `Shafarevich.lean`, `Shafarevich/*`, `RegistryChallenge.lean`, or
     `RegistrySolution.lean` (verified disconnected from the Comparator import graph).
   - Declares ZERO Lean axioms; defines explicit named `Prop` interfaces (`StableHeightInput`,
     `GeneratingPointInput`, `ChebotarevInput`) and derives `unfixed_count` and
     `separating_prime_of_input` conditionally.
3. **Honest Partial Scope Boundary:**
   Main geometric abelian-variety theorems (**Theorems 1.1, 1.2, 1.3(1), full 1.4**),
   Faltings-height normalization and base-change bounds (**Lemma 2.1, Corollary 2.3**), local
   different discriminant cap (**Lemma 2.2(1)**), analytic Artin–GRH and explicit Artin–Chebotarev
   (**Lemma 3.1, Proposition 3.2**), Brauer–Nesbitt/Faltings non-isogeny-to-trace step, and
   **Lemma 6.2(2)** are NOT formalized in Lean and are recorded honestly in `CLAIM_MAP.tsv`.
4. **Kernel & Comparator Hygiene:**
   - All `21` `.lean` files use Lean 4.35 `module` mode (`module` + `public import` + `@[expose] public section`).
   - Zero `sorry`, `admit`, `native_decide`, custom Lean postulates, or bare `import Mathlib` in
     `Shafarevich/`, `Companion/`, or `RegistrySolution.lean`.
   - `RegistryChallenge.lean` contains strictly the `2` deliberate statement-side `sorry`
     placeholders (`52` lines, lines `32, 50`).
   - `AUDIT.md` is generated directly by `python3 scripts/audit.py --markdown > AUDIT.md`.
