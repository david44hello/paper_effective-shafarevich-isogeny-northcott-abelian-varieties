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

1. **100% Unconditional Palomar Comparator Slate (11 targets, ZERO custom Lean axioms, ZERO external hypotheses in Comparator):**
   All `11` standalone Palomar Comparator targets in `lean/RegistryChallenge.lean` (`167` lines,
   pure Mathlib, `"definition_names": []`) and all `14` modules under `lean/Shafarevich/` plus
   root `lean/Shafarevich.lean` and `lean/RegistrySolution.lean` (`16` unconditional zero-sorry
   proof modules) are **100% unconditional**, depending strictly on Mathlib and Lean's three
   standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
2. **Isolated `UNREFEREED` Companion (`Companion.lean`, `Companion/ArithmeticInputs.lean`, `Companion/Chebotarev.lean`):**
   - **NEVER imported** by `Shafarevich.lean`, `Shafarevich/*`, `RegistryChallenge.lean`, or
     `RegistrySolution.lean` (verified disconnected from the Comparator import graph).
   - Declares ZERO Lean axioms; instead defines explicit named `Prop` interfaces
     (`StableHeightInput`, `GeneratingPointInput`, `ChebotarevInput`) restating the **UNREFEREED**
     statements-only December 7, 2026 arithmetic inequalities and quantitative Chebotarev bound,
     and proves `ShafarevichCompanion.unfixed_count` and
     `ShafarevichCompanion.separating_prime_of_input` (exact factor `200 * c_Ch * g^4 * 2^(16g^2) * B^2`)
     taking explicit proof arguments of those propositions.
3. **Honest Partial Scope Boundary:**
   The main geometric abelian-variety theorems (**Theorems 1.1, 1.2, 1.3(1), full 1.4**),
   Faltings-height normalization and base-change bounds (**Lemma 2.1, Corollary 2.3**), the
   local-different discriminant cap from a ramification locus `T` (**Lemma 2.2(1)**), analytic
   non-abelian Artin–GRH and explicit Artin–Chebotarev (**Lemma 3.1, Proposition 3.2**), the
   Brauer–Nesbitt/Faltings step from non-isogeny to a trace discrepancy, and Poincaré complete
   reducibility / regulator `r`-tuple reduction (**Lemma 6.2(2)**) are NOT formalized in Lean and
   are recorded honestly in `CLAIM_MAP.tsv`.
4. **Kernel & Comparator Hygiene:**
   - All `21` `.lean` files use Lean 4.35 `module` mode (`module` + `public import` + `@[expose] public section`).
   - Zero `sorry`, `admit`, `native_decide`, custom Lean postulates, or bare `import Mathlib` in
     `Shafarevich/`, `Companion/`, or `RegistrySolution.lean`.
   - `RegistryChallenge.lean` contains strictly the `11` deliberate statement-side `sorry`
     placeholders (`167` lines, lines `40, 58, 69, 74, 84, 90, 100, 123, 136, 151, 165`).
   - `AUDIT.md` is generated directly by `python3 scripts/audit.py --markdown > AUDIT.md`.
