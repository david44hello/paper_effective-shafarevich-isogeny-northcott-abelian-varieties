/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.Tactic

/-! # Denominators and lattice counts at the relative multiplicative Weil height -/

@[expose] public section
noncomputable section
namespace Shafarevich
open NumberField Height Module Finset Ideal
variable {K : Type*} [Field K] [NumberField K]

/-- One denominator clears x while bounding both the denominator and every
archimedean absolute value of the numerator by the relative height of x. -/
theorem height_box (x : K) : ∃ n : ℕ, n ≠ 0 ∧ ∃ a : 𝓞 K, (n:K)*x=a ∧
    (n:ℝ) ≤ mulHeight₁ x ∧ ∀ w : InfinitePlace K, w (a:K) ≤ mulHeight₁ x := by
  classical
  obtain ⟨n,hn,a,eq,norm⟩ := exists_nat_ne_zero_exists_integer_mul_eq_and_absNorm_span_eq_pow x
  refine ⟨n,hn,a,eq,?_⟩
  let V (w : InfinitePlace K) := ⨆ i, w (![(a:K),(n:K)] i)
  let F := ∏ᶠ (w : FinitePlace K), ⨆ i, w (![(a:K),(n:K)] i)
  let d := totalWeight K
  have dn : d ≠ 0 := (totalWeight_pos K).ne'
  have npos : (0:ℝ)<n := by exact_mod_cast hn.pos
  have e : mulHeight₁ x = (∏ w, V w ^ w.mult)*F := by
    rw [← mul_div_cancel_left₀ x (by exact_mod_cast hn : (n:K) ≠ 0),eq,mulHeight₁_div_eq_mulHeight,
      NumberField.mulHeight_eq (by simp [hn])]
  have normF : (n:ℝ)^(d-1)*F=1 := by
    have coe (i : Fin 2) : (![a,(n:𝓞 K)] i:K)=![(a:K),(n:K)] i := by fin_cases i <;> simp
    simpa [F,← totalWeight_eq_finrank,d,norm,coe] using
      absNorm_mul_finprod_finitePlace_eq_one (show ![a,(n:𝓞 K)] ≠ 0 by simp [hn])
  have nle (w) : (n:ℝ) ≤ V w := Finite.le_ciSup_of_le (1 : Fin 2) (by simp)
  have ale (w) : w (a:K) ≤ V w := Finite.le_ciSup_of_le (0 : Fin 2) le_rfl
  have vbound (w : InfinitePlace K) : V w ≤ mulHeight₁ x := by
    have slice : (n:ℝ)^(d-1) = (∏ v ∈ univ.erase w, (n:ℝ)^v.mult) * (n:ℝ)^(w.mult-1) := by
      apply mul_right_cancel₀ (b := (n:ℝ)) npos.ne'
      rw [pow_sub_one_mul dn, mul_assoc, pow_sub_one_mul w.mult_ne_zero, prod_erase_mul _ _ (mem_univ _)]
      change (n:ℝ)^(totalWeight K) = _
      rw [totalWeight_eq_sum_mult,← prod_pow_eq_pow_sum]
    have aux : (n:ℝ)^(d-1)*V w ≤ ∏ v, V v^v.mult := by
      calc
        _ = (∏ v ∈ univ.erase w, (n:ℝ)^v.mult)*((n:ℝ)^(w.mult-1)*V w) := by rw [slice,mul_assoc]
        _ ≤ (∏ v ∈ univ.erase w, V v^v.mult)*(V w^(w.mult-1)*V w) := by
          have vp (u : InfinitePlace K) : 0 ≤ V u := npos.le.trans (nle u)
          apply mul_le_mul
          · exact prod_le_prod₀ (fun _ _ => pow_nonneg npos.le _) (fun u _ => pow_le_pow_left₀ npos.le (nle u) _)
          · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ npos.le (nle w) _) (vp w)
          · exact mul_nonneg (pow_nonneg npos.le _) (vp w)
          · exact prod_nonneg fun u _ => pow_nonneg (vp u) _
        _ = _ := by rw [pow_sub_one_mul w.mult_ne_zero,prod_erase_mul _ _ (mem_univ _)]
    have fp : 0 ≤ F := finprod_nonneg fun _ => Real.iSup_nonneg_of_nonnegHomClass ..
    calc
      V w = ((n:ℝ)^(d-1)*V w)*F := by rw [mul_comm _ (V w),mul_assoc,normF,mul_one]
      _ ≤ _ := e ▸ mul_le_mul_of_nonneg_right aux fp
  exact ⟨(nle (Classical.choice (inferInstance : Nonempty (InfinitePlace K)))).trans (vbound _),
    fun w => (ale w).trans (vbound w)⟩

/-- Reduction modulo any integer larger than twice the radius separates all
algebraic integers in the archimedean box. -/
theorem integral_box_count (K : Type*) [Field K] [NumberField K] (R : ℝ) (m : ℕ)
    (positive : 0 < m) (wide : 2*R < m) :
    let T := {a : 𝓞 K // ∀ w : InfinitePlace K, w (a:K) ≤ R}
    Finite T ∧ Nat.card T ≤ m^finrank ℚ K := by
  classical
  let I := Ideal.span ({(m:𝓞 K)} : Set (𝓞 K))
  have nz : I ≠ ⊥ := by simp [I, positive.ne']
  letI : Finite (𝓞 K ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient nz
  let T := {a : 𝓞 K // ∀ w : InfinitePlace K, w (a:K) ≤ R}
  let f (a : T) := Ideal.Quotient.mk I a.val
  have inj : Function.Injective f := by
    intro a b he
    obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he)
    by_cases zero : z=0
    · exact Subtype.ext (sub_eq_zero.mp (by simpa [zero] using hz))
    have small (w : InfinitePlace K) : w (z:K) < 1 := by
      apply (lt_of_mul_lt_mul_left ?_ (by positivity : 0 ≤ (m:ℝ)))
      have eq : w ((a.val:K)-(b.val:K)) = (m:ℝ)*w (z:K) := by
        have h := congrArg (fun t : 𝓞 K => (t:K)) hz
        change (a.val:K)-(b.val:K)=(m:K)*(z:K) at h
        rw [h,map_mul]; simp
      rw [← eq,mul_one]
      calc
        _ ≤ w (a.val:K) + w (b.val:K) := by
          simpa [InfinitePlace.coe_apply,sub_eq_add_neg] using w.val.add_le (a.val:K) (-(b.val:K))
        _ ≤ R+R := add_le_add (a.property w) (b.property w)
        _ < _ := by linarith
    let w : InfinitePlace K := Classical.choice inferInstance
    exact False.elim ((small w).not_ge (InfinitePlace.one_le_of_lt_one zero (fun {_} _ => small _)))
  refine ⟨Finite.of_injective f inj,(Nat.card_le_card_of_injective f inj).trans_eq ?_⟩
  change Nat.card (𝓞 K ⧸ I) = _
  rw [← Submodule.cardQuot_apply,← Ideal.absNorm_apply,Ideal.absNorm_span_natCast,RingOfIntegers.rank]

end Shafarevich
