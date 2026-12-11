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

## Scope and inputs

Both statements assume two continuous representations by invertible n by n
matrices over the 2-adic integers. Their traces must differ at some group
element. For a Galois extension E/K and representations of Gal(E/K), the
first result gives a finite Galois intermediate extension L/K. The second
constructs a finite quotient for a group with a topology. The degree in the
first result and the quotient order in the second are each below 2^(2n²).
Both give a nonempty conjugation-stable subset on which every lift has
unequal traces.

These are steps in the proof of Theorem 1.3(2) in Section 5. Obtaining a
prime with the desired property requires additional arguments.

The [guide](WHAT_TO_READ.md) gives the precise kernel inclusions and explains
the direction of the divisibility test. The [proof steps](PROOF_STEPS.tsv)
distinguish the two compared theorems from the nine additional estimates.
The estimates are compiled and audited in `Shafarevich/`.

The UNREFEREED companion states `StableHeightInput`, `GeneratingPointInput`
and `ChebotarevInput` explicitly. Its two conditional deductions are isolated
from the compared proofs. The analytic prime bound and the deduction of a trace
discrepancy from non-isogeny remain outside these proofs.

The source files use Lean module mode. The two statement placeholders are
confined to `RegistryChallenge.lean`. See [the audit](AUDIT.md) for the
axioms of the declarations mapped in [the claim map](CLAIM_MAP.tsv).
