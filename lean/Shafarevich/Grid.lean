/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-! # Bounded simultaneous avoidance on an integer coefficient grid -/

@[expose] public section
namespace Shafarevich
open Finset

/-- In an s-dimensional grid of side s+1, deleting at most one point in each
fiber in direction i, for each i, still leaves a point. -/
theorem grid_escape {k : ℕ} (bad : Fin (k+1) → (Fin (k+1) → Fin (k+2)) → Prop)
    (thin : ∀ i x y, bad i x → bad i y → (∀ j, x (i.succAbove j)=y (i.succAbove j)) → x=y) :
    ∃ x, ∀ i, ¬ bad i x := by
  classical
  let D (i : Fin (k+1)) := univ.filter (bad i)
  have count (i : Fin (k+1)) : (D i).card ≤ (k+2)^k := by
    let f (x : D i) := fun j => x.val (i.succAbove j)
    have inj : Function.Injective f := fun x y e => Subtype.ext
      (thin i _ _ (mem_filter.mp x.property).2 (mem_filter.mp y.property).2 (congrFun e))
    simpa using Fintype.card_le_of_injective f inj
  have total : (univ.biUnion D).card ≤ (k+1)*(k+2)^k :=
    (card_biUnion_le_card_mul _ _ _ fun i _ => count i).trans_eq (by simp)
  have strict : (k+1)*(k+2)^k < (k+2)^(k+1) := by
    rw [pow_succ,mul_comm (k+1)]; gcongr <;> omega
  by_contra! h
  have cover : univ.biUnion D = univ := eq_univ_of_forall fun x => by
    obtain ⟨i,hi⟩ := h x
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  rw [cover] at total
  exact (not_lt_of_ge (by simpa using total)) strict

/-- Given a point visible in each component, a single integral combination
is visible in every component, with seminorm at most s² times the largest
input seminorm. Squaring gives the fourth-power height cost in the paper. -/
theorem single_point_bound {s : ℕ} {V : Type*} [SeminormedAddCommGroup V]
    {W : Fin s → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℚ (W i)]
    (φ : ∀ i, V →+ W i) (p : Fin s → V) (visible : ∀ i, φ i (p i) ≠ 0)
    {H : ℝ} (pos : 0 ≤ H) (bound : ∀ i, ‖p i‖ ≤ H) :
    ∃ c : Fin s → ℕ, (∀ i, c i ≤ s) ∧ (∀ i, φ i (∑ j, c j • p j) ≠ 0) ∧
      ‖∑ j, c j • p j‖ ≤ (s:ℝ)^2*H := by
  classical
  cases s with
  | zero => exact ⟨fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,by simp⟩
  | succ k =>
    let bad (i : Fin (k+1)) (x : Fin (k+1) → Fin (k+2)) :=
      (∑ j, (x j).val • φ i (p j)) = 0
    obtain ⟨x,good⟩ := grid_escape bad (by
      intro i x y hx hy rest
      change (∑ j, (x j).val • φ i (p j)) = 0 at hx
      change (∑ j, (y j).val • φ i (p j)) = 0 at hy
      rw [Fin.sum_univ_succAbove _ i] at hx hy
      simp_rw [rest] at hx
      have diag := add_right_cancel (hx.trans hy.symm)
      have eq : ((x i).val:ℚ)=((y i).val:ℚ) := smul_left_injective ℚ (visible i) (by simpa only [Nat.cast_smul_eq_nsmul] using diag)
      funext j
      obtain rfl | ⟨j,rfl⟩ := i.eq_self_or_eq_succAbove j
      · apply Fin.ext; exact_mod_cast eq
      · exact rest j)
    refine ⟨fun j => (x j).val,fun j => Nat.le_of_lt_succ (x j).isLt,fun i => ?_,?_⟩
    · simpa [bad,map_sum,map_nsmul] using good i
    · calc
        _ ≤ ∑ j, ‖(x j).val • p j‖ := norm_sum_le .. 
        _ ≤ ∑ _ : Fin (k+1), ((k+1:ℕ):ℝ)*H := by
          apply sum_le_sum; intro i _
          apply (norm_nsmul_le ..).trans
          exact mul_le_mul (by exact_mod_cast Nat.le_of_lt_succ (x i).isLt) (bound i) (norm_nonneg _) (by positivity)
        _ = _ := by simp; ring

end Shafarevich
