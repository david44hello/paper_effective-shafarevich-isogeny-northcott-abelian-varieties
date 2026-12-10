/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

/-! # Quantitative count of embedded fields of bounded degree and discriminant

The primitive-element construction uses the convex bodies and covolume
normalization of Mathlib's Hermite theorem. We keep the supplied degree cap
and count the polynomials and their roots explicitly. -/

@[expose] public section
noncomputable section
namespace Shafarevich
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Module Polynomial
open MeasureTheory MeasureTheory.Measure ZSpan NNReal ENNReal
open scoped IntermediateField

private theorem small_generator (K : Type*) [Field K] [NumberField K]
    {D Δ : ℕ} (dim : finrank ℚ K ≤ D) (disc : |discr K| ≤ Δ) :
    ∃ a : 𝓞 K, ℚ⟮(a:K)⟯ = ⊤ ∧
      ∀ w : InfinitePlace K, w (a:K) ≤ Real.sqrt Δ * 2^D+2 := by
  classical
  let B : ℝ≥0 := NNReal.sqrt Δ * 2^D + 1
  have mb : minkowskiBound K 1 < (B:ℝ≥0∞) := by
    have step : (NNReal.sqrt Δ*2^D:ℝ≥0) < B := by dsimp [B]; simp
    refine lt_of_le_of_lt ?_ (ENNReal.coe_lt_coe.mpr step)
    rw [minkowskiBound,volume_fundamentalDomain_fractionalIdealLatticeBasis,
      Units.val_one,FractionalIdeal.absNorm_one,Rat.cast_one,ENNReal.ofReal_one,one_mul,mixedEmbedding.finrank,
      volume_fundamentalDomain_latticeBasis,ENNReal.coe_mul,ENNReal.coe_pow,ENNReal.coe_ofNat,
      show (NNReal.sqrt Δ:ℝ≥0∞)=1*NNReal.sqrt Δ by rw [one_mul]]
    gcongr
    · exact pow_le_one₀ (by positivity) (by simp)
    · rwa [← NNReal.coe_le_coe,coe_nnnorm,Int.norm_eq_abs,← Int.cast_abs,NNReal.coe_natCast,← Int.cast_natCast,Int.cast_le]
    · exact one_le_two
  have bval : (B:ℝ) = Real.sqrt Δ*2^D+1 := by simp [B]
  let w₀ : InfinitePlace K := Classical.choice inferInstance
  obtain hr | hc := w₀.isReal_or_isComplex
  · obtain ⟨a,gen,sz⟩ := exists_primitive_element_lt_of_isReal K hr
      (mb.trans_le (le_mul_of_one_le_left' (by exact_mod_cast one_le_convexBodyLTFactor K)))
    refine ⟨a,gen,fun w => (sz w).le.trans ?_⟩
    change max (B:ℝ) 1 ≤ _
    rw [bval,max_le_iff]; have pos : 0 ≤ Real.sqrt Δ*(2:ℝ)^D := by positivity
    constructor <;> linarith
  · obtain ⟨a,gen,sz⟩ := exists_primitive_element_lt_of_isComplex K hc
      (mb.trans_le (le_mul_of_one_le_left' (by exact_mod_cast one_le_convexBodyLT'Factor K)))
    refine ⟨a,gen,fun w => (sz w).le.trans ?_⟩
    have s := Real.sq_sqrt (by positivity : 0 ≤ 1+(B:ℝ)^2)
    rw [← show (B:ℝ)+1 = Real.sqrt Δ*2^D+2 by rw [bval]; ring]
    nlinarith [B.coe_nonneg,Real.sqrt_nonneg (1+(B:ℝ)^2)]

/-- Actual intermediate fields inside any common characteristic-zero field.
The coefficient box depends only on the degree and discriminant caps. -/
theorem embedded_field_count (A : Type*) [Field A] [CharZero A] (D Δ : ℕ) :
    let C := ⌈(Real.sqrt Δ*2^D+2)^D*2^D⌉₊
    let S := {F : IntermediateField ℚ A // ∃ h : FiniteDimensional ℚ F,
      letI : NumberField F := @NumberField.mk _ _ inferInstance h
      finrank ℚ F ≤ D ∧ |discr F| ≤ Δ}
    Finite S ∧ Nat.card S ≤ (2*C+1)^(D+1)*D := by
  classical
  let H : ℝ := Real.sqrt Δ*2^D+2
  let C := ⌈H^D*(2:ℝ)^D⌉₊
  let P := {p : ℤ[X] // p.natDegree ≤ D ∧ ∀ i : Fin (D+1), |p.coeff i| ≤ (C:ℤ)}
  let Z := Finset.Icc (-(C:ℤ)) (C:ℤ)
  let code (p : P) (i : Fin (D+1)) : Z := ⟨_,Finset.mem_Icc.mpr (abs_le.mp (p.property.2 i))⟩
  have ci : Function.Injective code := by
    intro p q eq
    apply Subtype.ext; ext k
    by_cases hk : k < D+1
    · exact congrArg Subtype.val (congrFun eq ⟨k,hk⟩)
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt p.property.1 (by omega : D < k)),
          coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt q.property.1 (by omega : D < k))]
  letI : Finite P := Finite.of_injective code ci
  have count : Nat.card P ≤ (2*C+1)^(D+1) := by
    apply (Nat.card_le_card_of_injective code ci).trans_eq
    rw [Nat.card_fun,Nat.card_fin]; congr 1
    change Nat.card ↥(Finset.Icc (-(C:ℤ)) (C:ℤ))=_
    rw [Nat.card_eq_fintype_card,Fintype.card_coe,Int.card_Icc]; omega
  let S := {F : IntermediateField ℚ A // ∃ h : FiniteDimensional ℚ F,
    letI : NumberField F := @NumberField.mk _ _ inferInstance h
    finrank ℚ F ≤ D ∧ |discr F| ≤ Δ}
  have ex (F : S) : ∃ p : P, ∃ x ∈ p.val.rootSet A, ℚ⟮x⟯=F.val := by
    obtain ⟨hF,dim,disc⟩ := F.property
    letI : NumberField F.val := @NumberField.mk _ _ inferInstance hF
    obtain ⟨a,gen,sz⟩ := small_generator F.val dim disc
    let p := minpoly ℤ (a:F.val)
    have integral := a.isIntegral_coe
    have mp := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ integral
    have deg : p.natDegree ≤ D := by
      rw [Field.primitive_element_iff_minpoly_natDegree_eq,mp,(minpoly.monic integral).natDegree_map] at gen
      exact gen.symm ▸ dim
    have hH : 1 ≤ H := by dsimp [H]; linarith [show 0 ≤ Real.sqrt Δ*(2:ℝ)^D by positivity]
    have box : ∀ i : Fin (D+1), |(p.coeff i:ℝ)| ≤ C := by
      intro i
      have coeff := NumberField.Embeddings.coeff_bdd_of_norm_le ((InfinitePlace.le_iff_le (a:F.val) H).mp sz) i.val
      rw [mp,Polynomial.coeff_map,eq_intCast,Int.norm_cast_rat,Int.norm_eq_abs] at coeff
      apply coeff.trans
      apply le_trans _ (Nat.le_ceil _)
      rw [max_eq_left hH]
      gcongr
      exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide : 0 < 2) dim)
    refine ⟨⟨p,deg,fun i => by exact_mod_cast box i⟩,(a:F.val),?_,?_⟩
    · exact Polynomial.mem_rootSet.mpr ⟨minpoly.ne_zero integral,
        (Polynomial.aeval_algebraMap_eq_zero_iff A (a:F.val) p).mpr (minpoly.aeval ℤ _)⟩
    · have lifted := congrArg (IntermediateField.lift (F := F.val)) gen
      simpa [IntermediateField.lift_adjoin] using lifted
  let f (F : S) : Σ p : P, p.val.rootSet A :=
    ⟨(ex F).choose,⟨(ex F).choose_spec.choose,(ex F).choose_spec.choose_spec.1⟩⟩
  have inj : Function.Injective f := by
    intro F L eq
    have h := congrArg (fun z : Σ p : P, p.val.rootSet A => ℚ⟮z.2.val⟯) eq
    exact Subtype.ext ((ex F).choose_spec.choose_spec.2.symm.trans (h.trans (ex L).choose_spec.choose_spec.2))
  refine ⟨Finite.of_injective f inj,(Nat.card_le_card_of_injective f inj).trans ?_⟩
  letI : Fintype P := Fintype.ofFinite P
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑ _ : P, D := Finset.sum_le_sum fun p _ => (p.val.ncard_rootSet_le A).trans p.property.1
    _ ≤ _ := by simpa [Nat.card_eq_fintype_card] using Nat.mul_le_mul_right D count

end Shafarevich
