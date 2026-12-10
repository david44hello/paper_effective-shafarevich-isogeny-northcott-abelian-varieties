/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Shafarevich.Separator
public import Shafarevich.OpenKernel
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Tactic

/-! # A fixed-prime trace test for pairs of integral representations -/

@[expose] public section
noncomputable section
namespace Shafarevich
open Module Matrix
variable {G : Type*} [Group G]

/-- An actual difference of traces on two 2-adic representations gives a
finite quotient smaller than 2^(2n²). Every group element mapping into the
specified nonempty union of conjugacy classes has different traces. -/
theorem continuous_trace_separator [TopologicalSpace G] {n : ℕ}
    (ρ σ : G →* (Matrix (Fin n) (Fin n) ℤ_[2])ˣ)
    (hρ : Continuous (fun g => (ρ g).val)) (hσ : Continuous (fun g => (σ g).val))
    (diff : ∃ g, Matrix.trace (ρ g).val ≠ Matrix.trace (σ g).val) :
    ∃ (c : Con G) (C : Set c.Quotient) (a : ℤ_[2]), a ≠ 0 ∧ IsOpen (c.mk'.ker : Set G) ∧
      (∀ g, ρ g=1 → σ g=1 → c.mk' g=1) ∧ Finite c.Quotient ∧ Nat.card c.Quotient < 2^(2*n^2) ∧ C.Nonempty ∧
      (∀ h, ∀ y ∈ C, h*y*h⁻¹ ∈ C) ∧
      (∀ g, a ∣ Matrix.trace (ρ g).val - Matrix.trace (σ g).val) ∧
      (∀ g, c.mk' g ∈ C ↔ ¬ 2*a ∣ Matrix.trace (ρ g).val - Matrix.trace (σ g).val) ∧
      ∀ g, c.mk' g ∈ C → Matrix.trace (ρ g).val ≠ Matrix.trace (σ g).val := by
  classical
  let P := Matrix (Fin n) (Fin n) ℤ_[2]
  let f : G →* P × P := ((Units.coeHom P).comp ρ).prod ((Units.coeHom P).comp σ)
  let M := Algebra.adjoin ℤ_[2] (Set.range f)
  let v : G →* M := f.codRestrict M (fun g => Algebra.subset_adjoin ⟨g,rfl⟩)
  let T : P × P →ₗ[ℤ_[2]] ℤ_[2] :=
    (Matrix.traceLinearMap (Fin n) ℤ_[2] ℤ_[2]).comp (LinearMap.fst _ _ _) -
    (Matrix.traceLinearMap (Fin n) ℤ_[2] ℤ_[2]).comp (LinearMap.snd _ _ _)
  let τ := T.comp M.val.toLinearMap
  have eval (g : G) : τ (v g) = Matrix.trace (ρ g).val - Matrix.trace (σ g).val := rfl
  have spanM : M.toSubmodule = Submodule.span ℤ_[2] (Set.range f) := by
    have cl : Submonoid.closure (Set.range f) = MonoidHom.mrange f :=
      (MonoidHom.mrange f).closure_eq
    rw [Algebra.adjoin_eq_span,cl]
    rfl
  have span : Submodule.span ℤ_[2] (Set.range v) = ⊤ := by
    apply Submodule.map_injective_of_injective M.toSubmodule.injective_subtype
    rw [Submodule.map_span,Submodule.map_subtype_top,← Set.range_comp]
    exact spanM.symm
  letI : Module.Free ℤ_[2] M := inferInstanceAs (Module.Free ℤ_[2] M.toSubmodule)
  letI : Module.Finite ℤ_[2] M := inferInstanceAs (Module.Finite ℤ_[2] M.toSubmodule)
  let B := Module.finBasis ℤ_[2] M
  have rank : finrank ℤ_[2] M ≤ 2*n^2 := calc
    _ ≤ finrank ℤ_[2] (P × P) := LinearMap.finrank_le_finrank_of_injective M.toSubmodule.injective_subtype
    _ = _ := by simp [P,Module.finrank_prod, Module.finrank_matrix]; ring
  have invariant (h g : G) : τ (v (h*g*h⁻¹)) = τ (v g) := by
    rw [eval,eval]
    simp only [map_mul,map_inv,Units.val_mul,Matrix.trace_units_conj]
  obtain ⟨g,hg⟩ := diff
  obtain ⟨c,C,a,hc,ha,hf,hcard,nonempty,conj,divides,test⟩ := lattice_separator v B τ span
    ⟨g,by simpa only [eval,sub_ne_zero] using hg⟩ invariant
  have bound : Nat.card c.Quotient < 2^(2*n^2) := by
    exact lt_of_lt_of_le (by simpa only [Fintype.card_fin] using hcard)
      (Nat.pow_le_pow_right (by decide : 0 < 2) rank)
  have cv : Continuous v := (hρ.prodMk hσ).subtype_mk _
  have hopen : IsOpen (c.mk'.ker : Set G) := hc ▸ residual_kernel_open v B cv
  have killed (g : G) (h : ρ g=1) (k : σ g=1) : c.mk' g=1 := by
    have z : v g=v 1 := by
      apply Subtype.ext; change ((ρ g).val,(σ g).val)=((ρ 1).val,(σ 1).val); rw [h,k,map_one,map_one]
    subst c
    rw [← map_one (residualCongruence v B).mk']
    exact @Quotient.sound G (residualCongruence v B).toSetoid g 1 (congrArg (residueCoordinates B) z)
  refine ⟨c,C,a,ha,hopen,killed,hf,bound,nonempty,conj,fun g => divides (v g),test,?_⟩
  intro x hx e
  exact (test x).mp hx (by rw [eval,e,sub_self]; exact dvd_zero _)

/-- An actual difference of traces on two 2-adic representations gives a
finite quotient smaller than 2^(2n²). Every group element mapping into the
specified nonempty union of conjugacy classes has different traces. -/
theorem fixed_prime_trace_separator {n : ℕ}
    (ρ σ : G →* (Matrix (Fin n) (Fin n) ℤ_[2])ˣ)
    (diff : ∃ g, Matrix.trace (ρ g).val ≠ Matrix.trace (σ g).val) :
    ∃ (c : Con G) (C : Set c.Quotient) (a : ℤ_[2]), a ≠ 0 ∧
      Finite c.Quotient ∧ Nat.card c.Quotient < 2^(2*n^2) ∧ C.Nonempty ∧
      (∀ h, ∀ y ∈ C, h*y*h⁻¹ ∈ C) ∧
      (∀ g, a ∣ Matrix.trace (ρ g).val - Matrix.trace (σ g).val) ∧
      (∀ g, c.mk' g ∈ C ↔ ¬ 2*a ∣ Matrix.trace (ρ g).val - Matrix.trace (σ g).val) ∧
      ∀ g, c.mk' g ∈ C → Matrix.trace (ρ g).val ≠ Matrix.trace (σ g).val := by
  letI : TopologicalSpace G := ⊥
  letI : DiscreteTopology G := ⟨rfl⟩
  obtain ⟨c,C,a,ha,_,_,rest⟩ := continuous_trace_separator ρ σ continuous_of_discreteTopology continuous_of_discreteTopology diff
  exact ⟨c,C,a,ha,rest⟩

end Shafarevich
