/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.GroupTheory.Congruence.Hom
public import Mathlib.Tactic

/-! # Standalone Palomar challenge statements (2 unconditional uniform 2-adic trace-separator theorems; supporting counting estimates remain in the companion library lean/Shafarevich/ outside this challenge) -/

@[expose] public section
noncomputable section

namespace Shafarevich
open Module IntermediateField InfiniteGalois

theorem galois_trace_extension {K E : Type*} [Field K] [Field E] [Algebra K E] [IsGalois K E]
    {n : ℕ} (ρ σ : Gal(E/K) →* (Matrix (Fin n) (Fin n) ℤ_[2])ˣ)
    (hρ : Continuous (fun g => (ρ g).val)) (hσ : Continuous (fun g => (σ g).val))
    (diff : ∃ g, Matrix.trace (ρ g).val ≠ Matrix.trace (σ g).val) :
    ∃ L : IntermediateField K E, FiniteDimensional K L ∧ IsGalois K L ∧ finrank K L < 2^(2*n^2) ∧
      ∃ (res : Gal(E/K) →* Gal(L/K)) (C : Set Gal(L/K)),
        Function.Surjective res ∧ (∀ g (x : L), (res g x:E)=g x) ∧
        (∀ g, ρ g=1 → σ g=1 → res g=1) ∧ C.Nonempty ∧
        (∀ h, ∀ x ∈ C, h*x*h⁻¹ ∈ C) ∧
        ∀ g, res g ∈ C → Matrix.trace (ρ g).val ≠ Matrix.trace (σ g).val := by
  sorry

end Shafarevich

namespace Shafarevich
open Module Matrix
variable {G : Type*} [Group G]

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
  sorry

end Shafarevich
