/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Shafarevich.PrimeSets
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.RamificationInertia.Basic
public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! # Explicit count of finite-place sets of bounded logarithmic norm -/

@[expose] public section
noncomputable section
namespace Shafarevich
open NumberField Module Ideal IsDedekindDomain Finset

private theorem place_labels (K : Type*) [Field K] [NumberField K] :
    ∃ label : FinitePlace K → Nat.Primes × Fin (finrank ℚ K), Function.Injective label ∧
      ∀ v, (label v).1.val ≤ v.maximalIdeal.asIdeal.absNorm := by
  classical
  let P (w : FinitePlace K) := w.maximalIdeal.asIdeal
  let under (w : FinitePlace K) : Nat.Primes := ⟨((P w).under ℤ).absNorm, by
    letI : (P w).IsPrime := w.maximalIdeal.isPrime
    letI : NeZero (P w) := ⟨w.maximalIdeal.ne_bot⟩
    exact Nat.absNorm_under_prime (P w)⟩
  let base (p : Nat.Primes) := Ideal.span ({(p.val : ℤ)} : Set ℤ)
  have nz (p : Nat.Primes) : base p ≠ ⊥ := by simp [base,p.property.ne_zero]
  letI basePrime (p : Nat.Primes) : (base p).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast p.property.ne_zero)).mpr (Nat.prime_iff_prime_int.mp p.property)
  letI baseMax (p : Nat.Primes) : (base p).IsMaximal := (basePrime p).isMaximal (nz p)
  let above (p : Nat.Primes) := IsDedekindDomain.primesOverFinset (base p) (𝓞 K)
  have count (p : Nat.Primes) : (above p).card ≤ finrank ℚ K := by
    exact Ideal.card_primesOverFinset_le_finrank (𝓞 K) ℚ K (nz p)
  have mem (v : FinitePlace K) : P v ∈ above (under v) :=
    (IsDedekindDomain.mem_primesOverFinset_iff (nz (under v)) _).mpr ⟨v.maximalIdeal.isPrime,Int.liesOver_span_absNorm _⟩
  let slot (p : Nat.Primes) (I : Ideal (𝓞 K)) : ℕ :=
    if h : I ∈ above p then (Fintype.equivFin (above p) ⟨I,h⟩).val else 0
  have small (v : FinitePlace K) : slot (under v) (P v) < finrank ℚ K := by
    simp only [slot,dif_pos (mem v)]
    exact lt_of_lt_of_le (Fin.isLt _) (by simpa using count (under v))
  let label (v : FinitePlace K) : Nat.Primes × Fin (finrank ℚ K) := (under v,⟨_,small v⟩)
  refine ⟨label,?_,fun w => Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr w.maximalIdeal.ne_bot)) (Int.absNorm_under_dvd_absNorm (P w))⟩
  · intro x y h
    have hp : under x=under y := congrArg Prod.fst h
    have hi : slot (under x) (P x)=slot (under y) (P y) := congrArg (fun q : Nat.Primes × Fin (finrank ℚ K) => q.2.val) h
    have hy : P y ∈ above (under x) := hp ▸ mem y
    rw [← hp] at hi
    simp only [slot,dif_pos (mem x),dif_pos hy] at hi
    have eq := (Fintype.equivFin (above (under x))).injective (Fin.ext hi)
    exact FinitePlace.maximalIdeal_injective (IsDedekindDomain.HeightOneSpectrum.ext_iff.mpr (congrArg Subtype.val eq))

/-- The paper's bad-reduction locus estimate for the actual finite places of K. -/
theorem bad_reduction_sets (K : Type*) [Field K] [NumberField K] (X : ℝ) (hX : 0 ≤ X) :
    let S := {s : Finset (FinitePlace K) // ∑ v ∈ s, Real.log (v.maximalIdeal.asIdeal.absNorm : ℝ) ≤ X}
    Finite S ∧ (Nat.card S : ℝ) ≤ 2^(finrank ℚ K) * Real.exp (2*X) := by
  classical
  dsimp only
  let N (w : FinitePlace K) := w.maximalIdeal.asIdeal.absNorm
  let M := ⌊Real.exp X⌋₊
  obtain ⟨label,hinj,hle⟩ := place_labels K
  obtain ⟨finite,card⟩ := prime_set_count (M := M) label hinj N hle
  let T := {s : Finset (FinitePlace K) // ∏ v ∈ s, N v ≤ M}
  let S := {s : Finset (FinitePlace K) // ∑ v ∈ s, Real.log (N v : ℝ) ≤ X}
  let f (s : S) : T := ⟨s.val,by
    apply Nat.le_floor
    have h := Real.exp_le_exp.mpr s.property
    rw [Real.exp_sum] at h
    have positive (w : FinitePlace K) : (0 : ℝ) < N w := by exact_mod_cast lt_of_lt_of_le (label w).1.property.pos (hle w)
    simpa only [Nat.cast_prod, Real.exp_log (positive _)] using h⟩
  have inj : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun z : T => z.val) h)
  refine ⟨Finite.of_injective f inj,?_⟩
  have hc : Nat.card S ≤ 2^finrank ℚ K*M^2 := (Nat.card_le_card_of_injective f inj).trans card
  calc
    _ ≤ (2 : ℝ)^finrank ℚ K*(M:ℝ)^2 := by exact_mod_cast hc
    _ ≤ (2 : ℝ)^finrank ℚ K*(Real.exp X)^2 := by gcongr; exact Nat.floor_le (Real.exp_pos X).le
    _ = _ := by rw [two_mul,Real.exp_add,pow_two]

end Shafarevich
