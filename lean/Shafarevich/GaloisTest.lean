/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Shafarevich.TraceTest
public import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Tactic

/-! # A bounded finite Galois extension detecting a trace discrepancy -/

@[expose] public section
noncomputable section
namespace Shafarevich
open Module IntermediateField InfiniteGalois

/-- For continuous representations of any Galois group with its Krull
topology, the actual fixed field of the residual kernel is a finite Galois
extension. Restriction detects a trace discrepancy on a nonempty union of
conjugacy classes. A subgroup acting trivially on both representations fixes
this field pointwise. -/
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
  classical
  obtain ⟨c,C,a,_,hopen,killed,_,bound,nonempty,conj,_,_,separates⟩ :=
    continuous_trace_separator ρ σ hρ hσ diff
  let H : ClosedSubgroup Gal(E/K) := ⟨c.mk'.ker,c.mk'.ker.isClosed_of_isOpen hopen⟩
  letI : H.Normal := inferInstanceAs c.mk'.ker.Normal
  let L := IntermediateField.fixedField H.toSubgroup
  have eq : L.fixingSubgroup=H.toSubgroup := InfiniteGalois.fixingSubgroup_fixedField H
  have openL : IsOpen (L.fixingSubgroup : Set Gal(E/K)) := eq ▸ hopen
  have normalL : L.fixingSubgroup.Normal := eq ▸ inferInstanceAs H.Normal
  obtain ⟨fin,gal⟩ := (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois L).mp ⟨openL,normalL⟩
  letI : FiniteDimensional K L := fin
  letI : IsGalois K L := gal
  let q := QuotientGroup.quotientKerEquivOfSurjective c.mk' c.mk'_surjective
  let e : c.Quotient ≃* Gal(L/K) := q.symm.trans (InfiniteGalois.normalAutEquivQuotient H)
  let res := e.toMonoidHom.comp c.mk'
  have value (g : Gal(E/K)) : res g = AlgEquiv.restrictNormalHom L g := by
    change InfiniteGalois.normalAutEquivQuotient H (q.symm (c.mk' g))=_
    have h : q (QuotientGroup.mk g) = c.mk' g := rfl
    rw [← h,q.symm_apply_apply]
    exact InfiniteGalois.normalAutEquivQuotient_apply H g
  refine ⟨L,fin,gal,?_,res,e '' C,e.surjective.comp c.mk'_surjective,
    fun g x => ?_,fun g hr hs => ?_,nonempty.image e,?_,?_⟩
  · rw [← IsGalois.card_aut_eq_finrank,← Nat.card_congr e.toEquiv]
    exact bound
  · rw [value]; exact g.restrictNormal_commutes L x
  · change e (c.mk' g)=1
    rw [killed g hr hs,map_one]
  · rintro h _ ⟨x,hx,rfl⟩
    obtain ⟨y,rfl⟩ := e.surjective h
    exact ⟨y*x*y⁻¹,conj _ _ hx,by simp⟩
  · rintro g ⟨x,hx,he⟩
    exact separates g (e.injective he ▸ hx)

end Shafarevich
