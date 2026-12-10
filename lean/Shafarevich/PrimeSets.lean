/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Shafarevich.Tuples
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-! # Counting squarefree products of primes distributed among D slots -/

@[expose] public section
noncomputable section
namespace Shafarevich
open Finset PositiveTupleCount

theorem prime_set_count {V : Type*} {D M : ℕ} (label : V → Nat.Primes × Fin D)
    (inj : Function.Injective label) (N : V → ℕ) (leNorm : ∀ v, (label v).1.val ≤ N v) :
    Finite {S : Finset V // ∏ v ∈ S, N v ≤ M} ∧
      Nat.card {S : Finset V // ∏ v ∈ S, N v ≤ M} ≤ 2^D*M^2 := by
  classical
  let slots (S : Finset V) (i : Fin D) := ∏ v ∈ S.filter (fun v => (label v).2=i), (label v).1.val
  have pos (S : Finset V) (i : Fin D) : 0 < slots S i :=
    prod_pos fun v _ => (label v).1.property.pos
  have recover (S : Finset V) (v : V) : v ∈ S ↔ (label v).1.val ∣ slots S (label v).2 := by
    constructor
    · intro hv; exact dvd_prod_of_mem _ (mem_filter.mpr ⟨hv,rfl⟩)
    · intro hd
      obtain ⟨w,hw,dvd⟩ := ((label v).1.property.prime.dvd_finsetProd_iff _).mp hd
      obtain ⟨hw,hs⟩ := mem_filter.mp hw
      have e := (Nat.prime_dvd_prime_iff_eq (label v).1.property (label w).1.property).mp dvd
      have eq : v=w := inj (Prod.ext (Subtype.ext e) hs.symm)
      exact eq ▸ hw
  let T := {S : Finset V // ∏ v ∈ S, N v ≤ M}
  have prodBound (S : T) : ∏ i, slots S.val i ≤ M := by
    calc
      _ = ∏ v ∈ S.val, (label v).1.val := prod_fiberwise S.val _ _
      _ ≤ _ := (prod_le_prod (fun v _ => leNorm v)).trans S.property
  let code (S : T) (i : Fin D) : Fin M :=
    ⟨slots S.val i-1,by
      have := entry_le_of_prod_le (pos S.val) (prodBound S) i
      have := pos S.val i; omega⟩
  have decode (S : T) i : (code S i).val+1=slots S.val i := Nat.sub_add_cancel (pos _ _)
  let f (S : T) : admissibleTuples D M := ⟨code S,mem_filter.mpr ⟨mem_univ _,by
    simp_rw [decode]; exact prodBound S⟩⟩
  have injective : Function.Injective f := by
    intro S U h
    apply Subtype.ext
    ext v
    rw [recover S.val v,recover U.val v]
    have e := congrArg (fun a : admissibleTuples D M => (a.val (label v).2).val+1) h
    change (code S _).val+1=(code U _).val+1 at e
    rw [decode,decode] at e
    rw [e]
  refine ⟨Finite.of_injective f injective,?_⟩
  exact (Nat.card_le_card_of_injective f injective).trans (by simpa using card_admissibleTuples_le D M)

end Shafarevich
