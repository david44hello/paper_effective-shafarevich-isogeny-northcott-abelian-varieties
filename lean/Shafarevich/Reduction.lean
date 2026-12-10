/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.GroupTheory.Congruence.Hom
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-! # The intrinsic residual quotient of a finite free image algebra -/

@[expose] public section
noncomputable section
namespace Shafarevich
open Module
variable {G A ι : Type*} [Group G] [Ring A] [Algebra ℤ_[2] A] [Fintype ι]

private theorem residue_zero (x : ℤ_[2]) : PadicInt.toZMod x = 0 ↔ (2 : ℤ_[2]) ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]
  norm_num

/-- Reduction of coordinates in a basis of the algebra itself. -/
def residueCoordinates (B : Basis ι ℤ_[2] A) (x : A) : ι → ZMod 2 :=
  fun i => PadicInt.toZMod (B.repr x i)

theorem residue_eq_iff (B : Basis ι ℤ_[2] A) (x y : A) :
    residueCoordinates B x = residueCoordinates B y ↔ ∃ z : A, x-y=(2 : ℤ_[2]) • z := by
  constructor
  · intro h
    have divs (i : ι) : (2 : ℤ_[2]) ∣ B.repr (x-y) i := by
      apply (residue_zero _).mp
      rw [map_sub, Finsupp.sub_apply, map_sub, sub_eq_zero]
      exact congrFun h i
    choose k hk using divs
    refine ⟨B.equivFun.symm k,B.equivFun.injective ?_⟩
    rw [map_smul,B.equivFun.apply_symm_apply]
    exact funext hk
  · rintro ⟨z,hz⟩
    funext i
    apply sub_eq_zero.mp
    change PadicInt.toZMod (B.repr x i) - PadicInt.toZMod (B.repr y i) = 0
    rw [← map_sub]
    apply (residue_zero _).mpr
    exact ⟨B.repr z i,by simpa using congrArg (fun a => B.repr a i) hz⟩

/-- The kernel relation on the original group. -/
def residualCongruence (ρ : G →* A) (B : Basis ι ℤ_[2] A) : Con G where
  toSetoid := Setoid.ker (residueCoordinates B ∘ ρ)
  mul' := by
    intro x y w z h₁ h₂
    obtain ⟨u,hu⟩ := (residue_eq_iff B _ _).mp h₁
    obtain ⟨v,hv⟩ := (residue_eq_iff B _ _).mp h₂
    apply (residue_eq_iff B _ _).mpr
    refine ⟨u*ρ w+ρ y*v,?_⟩
    rw [map_mul,map_mul,smul_add,← smul_mul_assoc,← mul_smul_comm,← hu,← hv]
    noncomm_ring

/-- If zero has no group representative, the quotient embeds into the nonzero
vectors in the residual coordinate space. -/
theorem residual_size (ρ : G →* A) (B : Basis ι ℤ_[2] A)
    (nz : ∀ g : G, residueCoordinates B (ρ g) ≠ 0) :
    Finite (residualCongruence ρ B).Quotient ∧
      Nat.card (residualCongruence ρ B).Quotient < 2^Fintype.card ι := by
  classical
  let c := residualCongruence ρ B
  let code (q : c.Quotient) : ι → ZMod 2 :=
    c.liftOn q (residueCoordinates B ∘ ρ) (fun _ _ h => h)
  have inj : Function.Injective code := by
    rintro ⟨x⟩ ⟨y⟩ h
    exact Quotient.sound h
  letI : Finite c.Quotient := Finite.of_injective code inj
  refine ⟨inferInstance,?_⟩
  have miss : ¬ Function.Surjective code := by
    intro s
    obtain ⟨⟨g⟩,h⟩ := s 0
    exact nz g h
  letI : Fintype c.Quotient := Fintype.ofFinite _
  have card := Fintype.card_lt_of_injective_of_notMem (f := code) inj (show (0 : ι → ZMod 2) ∉ Set.range code from by
    rintro ⟨⟨g⟩,h⟩; exact nz g h)
  simpa [Nat.card_eq_fintype_card, ZMod.card] using card

end Shafarevich
