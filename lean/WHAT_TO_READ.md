# Uniform 2-adic trace separation by finite quotients and Galois extensions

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

## 1. The two compared results

1. [The extension](Shafarevich/GaloisTest.lean) is
   `Shafarevich.galois_trace_extension`. Restriction from Gal(E/K) onto
   Gal(L/K) is surjective. Its kernel contains the intersection of the two
   representation kernels. The statement identifies the map by its action
   on L. Its kernel is open because L/K is finite.
2. [The quotient](Shafarevich/TraceTest.lean) is
   `Shafarevich.continuous_trace_separator`. Its quotient map has an open
   kernel containing the same intersection. Some nonzero 2-adic integer a
   divides every trace difference. The quotient class of an element belongs
   to the separating subset exactly when its trace difference is **not**
   divisible by 2a. This implies unequal traces. A nonzero difference
   divisible by 2a would fail the test.

For n = 2g the degree bound becomes 2^(8g²), as used in the paper.
These arguments start with a trace discrepancy. They do not deduce it from
non-isogeny or select a prime by Chebotarev.

## 2. Supporting library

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
`RegistrySolution.lean`. They define explicit named `Prop` interfaces (`StableHeightInput`, `GeneratingPointInput`, `ChebotarevInput`) and derive
`ShafarevichCompanion.unfixed_count` and `ShafarevichCompanion.separating_prime_of_input`
under explicit hypotheses.

## 4. Not Formalized

Recorded honestly in `CLAIM_MAP.tsv`:
- **Theorems 1.1, 1.2, 1.3(1), full 1.4**;
- **Lemma 2.1 & Corollary 2.3** (Faltings-height normalization and base-change stable height);
- **Lemma 2.2(1)** (Hensel local-different discriminant cap from a ramification locus `T`);
- **Lemma 3.1 & Proposition 3.2** (non-abelian Artin–GRH and explicit `C^1`-weighted Artin–Chebotarev);
- Brauer–Nesbitt / Faltings passage from non-isogeny to trace discrepancy and **Lemma 6.2(2)**.

## 5. Verification

From `lean/`, run `bash scripts/check.sh`. The command audits 13 declarations
on seven mapped rows. The two selected statements can be inspected with
`lake env lean PrintAxioms.lean`. Each depends only on `propext`,
`Classical.choice` and `Quot.sound`. The two deliberate placeholders in
`RegistryChallenge.lean` mark the statements for comparison.

The unchanged library export contained 68,501 records. All seven checker
runs passed. The replay script runs Lean default and paranoid modes,
lean4lean, bundled NanoDa, con-leche and con-ron. Standalone NanoDa 0.4.32
checked the same export separately. The two NanoDa runs use the same
implementation. Standalone NanoDa reported a printing diagnostic with
zero typechecking errors.

The two selected statements passed standard, external NanoDa 0.4.32 and
paranoid comparison. With Comparator installed, the standard command is
`lake comparator --config=comparator.json`. The other nine counting estimates
are outside this comparison.
