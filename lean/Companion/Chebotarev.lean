/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Shafarevich.TraceTest
public import Companion.ArithmeticInputs
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! # UNREFEREED separating-prime input and the all-dimensions cutoff -/

@[expose] public section
noncomputable section
namespace ShafarevichCompanion
open NumberField Module
variable {K G : Type*} [Field K] [NumberField K] [Group G] [TopologicalSpace G]

/-- The quantitative Chebotarev assertion used for a fixed Frobenius and
inertia assignment. The analytic estimates needed to establish this input
are external to this package. -/
def ChebotarevInput (Frob : FinitePlace K → G) (I : FinitePlace K → Subgroup G)
    (S : Finset (FinitePlace K)) (M cCh : ℝ) : Prop :=
  ∀ (q : Con G), IsOpen (q.mk'.ker : Set G) → Finite q.Quotient →
    (∀ v ∉ S, ∀ t ∈ I v, q.mk' t=1) →
    ∀ C : Set q.Quotient, C.Nonempty → (∀ h, ∀ x ∈ C, h*x*h⁻¹∈C) →
    ∃ v ∉ S, q.mk' (Frob v) ∈ C ∧ (v.maximalIdeal.asIdeal.absNorm:ℝ) ≤
      cCh*((Nat.card q.Quotient:ℝ)^2 / Nat.card C)*(1+Real.log (Nat.card q.Quotient))^2*M^2

/-- The numerical factor 200 and the fixed-prime bound for continuous
representations, given the stated analytic input and trivial inertia off S. -/
theorem separating_prime_of_input {g : ℕ} (hg : 1 ≤ g)
    (ρ σ : G →* (Matrix (Fin (2*g)) (Fin (2*g)) ℤ_[2])ˣ)
    (hρ : Continuous (fun t => (ρ t).val)) (hσ : Continuous (fun t => (σ t).val))
    (diff : ∃ t, Matrix.trace (ρ t).val ≠ Matrix.trace (σ t).val)
    (Frob : FinitePlace K → G) (I : FinitePlace K → Subgroup G) (S : Finset (FinitePlace K))
    (unramified : ∀ v ∉ S, ∀ t ∈ I v, ρ t=1 ∧ σ t=1)
    {B M cCh : ℝ} (hc : 0 ≤ cCh) (hm : 0 ≤ M) (hB : M ≤ 2*B)
    (input : ChebotarevInput Frob I S M cCh) :
    ∃ v ∉ S, Matrix.trace (ρ (Frob v)).val ≠ Matrix.trace (σ (Frob v)).val ∧
      (v.maximalIdeal.asIdeal.absNorm:ℝ) ≤ 200*cCh*(g:ℝ)^4*2^(16*g^2)*B^2 := by
  classical
  obtain ⟨q,C,_,_,ho,killed,hf,size,pos,conj,_,_,sep⟩ := Shafarevich.continuous_trace_separator ρ σ hρ hσ diff
  letI : Finite q.Quotient := hf
  letI : Nonempty C := pos.to_subtype
  obtain ⟨v,hv,hcsep,norm⟩ := input q ho hf (fun v hv t ht =>
    killed _ (unramified v hv t ht).1 (unramified v hv t ht).2) C pos conj
  refine ⟨v,hv,sep _ hcsep,norm.trans ?_⟩
  let h := (Nat.card q.Quotient:ℝ)
  have h1 : 1 ≤ h := by dsimp [h]; exact_mod_cast (Nat.card_pos (α := q.Quotient))
  have c1 : (1:ℝ) ≤ Nat.card C := by exact_mod_cast (Nat.card_pos (α := C))
  have g1 : (1:ℝ) ≤ g := by exact_mod_cast hg
  have hle : h ≤ (2:ℝ)^(8*g^2) := by
    have same : 2*(2*g)^2=8*g^2 := by ring
    rw [same] at size
    dsimp [h]; exact_mod_cast size.le
  have lhle : Real.log h ≤ (8*(g:ℝ)^2)*Real.log 2 := by
    have e := Real.log_le_log (by linarith : 0 < h) hle
    simpa only [Real.log_pow,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] using e
  have logb : 1+Real.log h ≤ 7*(g:ℝ)^2 := by
    have h2 : Real.log 2 ≤ 3/4 := by linarith [Real.log_two_lt_d9]
    nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 8*(g:ℝ)^2),sq_nonneg ((g:ℝ)-1)]
  change cCh*(h^2/(Nat.card C:ℝ))*(1+Real.log h)^2*M^2 ≤ _
  calc
    _ ≤ cCh*((2:ℝ)^(8*g^2))^2*(7*(g:ℝ)^2)^2*(2*B)^2 := by
      have dem : h^2/(Nat.card C:ℝ) ≤ h^2 := div_le_self (sq_nonneg _) c1
      gcongr <;> first | exact dem.trans (pow_le_pow_left₀ (by linarith) hle 2) | exact logb | exact hB |
        exact add_nonneg zero_le_one (Real.log_nonneg h1) | linarith
    _ = 196*cCh*(g:ℝ)^4*2^(16*g^2)*B^2 := by rw [← pow_mul,show 8*g^2*2=16*g^2 by ring]; ring
    _ ≤ _ := by gcongr <;> norm_num

end ShafarevichCompanion
