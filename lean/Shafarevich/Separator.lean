/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Shafarevich.Reduction
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-! # An intrinsic finite quotient detecting trace discrepancies -/

@[expose] public section
noncomputable section
namespace Shafarevich
open Module Submodule.IsPrincipal
variable {G A ι : Type*} [Group G] [Ring A] [Algebra ℤ_[2] A] [Fintype ι]

private theorem primitive_value (ρ : G →* A) (τ : A →ₗ[ℤ_[2]] ℤ_[2])
    (span : Submodule.span ℤ_[2] (Set.range ρ) = ⊤) (diff : ∃ g, τ (ρ g) ≠ 0) :
    ∃ a : ℤ_[2], a ≠ 0 ∧ (∀ x : A, a ∣ τ x) ∧ ∃ g, ¬ 2*a ∣ τ (ρ g) := by
  let I : Ideal ℤ_[2] := LinearMap.range τ
  let a := generator I
  have all (x : A) : a ∣ τ x := (mem_iff_generator_dvd I).mp ⟨x,rfl⟩
  obtain ⟨g,hg⟩ := diff
  have ha : a ≠ 0 := by intro e; have h := all (ρ g); rw [e,zero_dvd_iff] at h; exact hg h
  refine ⟨a, ha, all, ?_⟩
  by_contra! none
  let J := Ideal.span ({2*a} : Set ℤ_[2])
  have sub : Submodule.span ℤ_[2] (Set.range ρ) ≤ Submodule.comap τ J := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,rfl⟩
    exact Ideal.mem_span_singleton.mpr (none u)
  obtain ⟨x,hx⟩ := (show a ∈ LinearMap.range τ from generator_mem I)
  have dvd : 2*a ∣ τ x := Ideal.mem_span_singleton.mp (sub (span ▸ Submodule.mem_top))
  obtain ⟨t,ht⟩ := hx ▸ dvd
  have h : (1 : ℤ_[2]) = 2*t := mul_left_cancel₀ ha (by linear_combination ht)
  have e := congrArg (PadicInt.toZMod (p := 2)) h
  have two : PadicInt.toZMod (2 : ℤ_[2]) = 0 := by
    change PadicInt.toZMod ((2 : ℕ) : ℤ_[2]) = 0
    rw [map_natCast]; decide
  simpa only [map_one,map_mul,two,zero_mul,one_ne_zero] using e

/-- The primitive part of a conjugacy-invariant linear form distinguishes a
nonempty union of conjugacy classes in a uniformly bounded finite quotient. -/
theorem lattice_separator (ρ : G →* A) (B : Basis ι ℤ_[2] A) (τ : A →ₗ[ℤ_[2]] ℤ_[2])
    (span : Submodule.span ℤ_[2] (Set.range ρ) = ⊤) (diff : ∃ g, τ (ρ g) ≠ 0)
    (conj : ∀ h g : G, τ (ρ (h*g*h⁻¹)) = τ (ρ g)) :
    ∃ (c : Con G) (C : Set c.Quotient) (a : ℤ_[2]), c = residualCongruence ρ B ∧ a ≠ 0 ∧
      Finite c.Quotient ∧ Nat.card c.Quotient < 2^Fintype.card ι ∧ C.Nonempty ∧
      (∀ h, ∀ x ∈ C, h*x*h⁻¹ ∈ C) ∧ (∀ x : A, a ∣ τ x) ∧
      ∀ g : G, c.mk' g ∈ C ↔ ¬ 2*a ∣ τ (ρ g) := by
  classical
  obtain ⟨a,ha,all,g,hg⟩ := primitive_value ρ τ span diff
  let c := residualCongruence ρ B
  let C : Set c.Quotient := c.mk' '' {x : G | ¬ 2*a ∣ τ (ρ x)}
  have nz (x : G) : residueCoordinates B (ρ x) ≠ 0 := by
    intro h
    have zc : residueCoordinates B (0 : A) = 0 := by ext; simp [residueCoordinates]
    obtain ⟨z,hz⟩ := (residue_eq_iff B _ _).mp (h.trans zc.symm)
    rw [sub_zero] at hz
    have e : ρ g=(2 : ℤ_[2]) • (z*ρ (x⁻¹*g)) := by
      rw [← smul_mul_assoc,← hz,← map_mul]; simp
    obtain ⟨t,ht⟩ := all (z*ρ (x⁻¹*g))
    exact hg ⟨t,by rw [e,map_smul,smul_eq_mul,ht,mul_assoc]⟩
  obtain ⟨finite,count⟩ := residual_size ρ B nz
  have same {x y : G} (h : c.mk' x = c.mk' y) : 2*a ∣ τ (ρ x)-τ (ρ y) := by
    obtain ⟨z,hz⟩ := (residue_eq_iff B _ _).mp (Quotient.exact h)
    obtain ⟨t,ht⟩ := all z
    exact ⟨t,by rw [← map_sub,hz,map_smul,smul_eq_mul,ht,mul_assoc]⟩
  refine ⟨c,C,a,rfl,ha,finite,count,⟨_,⟨g,hg,rfl⟩⟩,?_,all,?_⟩
  · rintro h _ ⟨x,hx,rfl⟩
    obtain ⟨u,rfl⟩ := c.mk'_surjective h
    exact ⟨u*x*u⁻¹,by simpa only [Set.mem_ofPred_eq,conj] using hx,by rw [map_mul,map_mul,map_inv]⟩
  · intro y
    constructor
    · rintro ⟨x,hx,he⟩ hy
      exact hx ((sub_add_cancel (τ (ρ x)) (τ (ρ y))) ▸ dvd_add (same he) hy)
    · intro hy; exact ⟨y,hy,rfl⟩

end Shafarevich
