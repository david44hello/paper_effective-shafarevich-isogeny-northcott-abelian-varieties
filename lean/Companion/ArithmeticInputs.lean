/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Shafarevich.BadLoci
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.Computability.Ackermann
import Mathlib.Tactic

/-! # UNREFEREED arithmetic inputs, with explicit data and conditional consequences

The family X can index isomorphism classes. Actual abelian varieties, their
stable heights, generating points and good reduction enter through the stated
data and hypotheses. This interface records the inequalities used in the manuscript. -/

@[expose] public section
noncomputable section
namespace ShafarevichCompanion
open NumberField Module Finset
variable {K : Type*} [Field K] [NumberField K]

def primeCost (S : Finset (FinitePlace K)) : ℝ :=
  ∑ v ∈ S, Real.log (v.maximalIdeal.asIdeal.absNorm : ℝ)

def heightConstant (g n D : ℕ) := ack 28 (g+n+D+5)

def langConstant (g D : ℕ) : ℝ := (2*(D:ℝ))^(ack 32 g)

/-- The announced stable-height inequality, for a family with the supplied
stable Faltings height and good-reduction predicate. -/
def StableHeightInput {X : Type*} (g : ℕ) (height : X → ℝ)
    (good : X → Finset (FinitePlace K) → Prop) : Prop :=
  ∀ x S, good x S → ∀ n : ℕ, height x ≤ ((g:ℝ)/2+1/((n:ℝ)+1)) *
    ((Real.log |(NumberField.discr K : ℝ)|+primeCost S)/finrank ℚ K) +
    heightConstant g n (finrank ℚ K)

/-- The single generating point part of the announced Lang--Silverman input.
The predicate generating selects a point generating up to endomorphisms and isogeny. -/
def GeneratingPointInput {X : Type*} {P : X → Type*} (g : ℕ)
    (height : ∀ x, P x → ℝ) (generating : ∀ x, P x → Prop) (stable : X → ℝ)
    (good : X → Finset (FinitePlace K) → Prop) : Prop :=
  ∀ x p, generating x p → let h := langConstant g (finrank ℚ K)*height x p
    1 ≤ h ∧ stable x ≤ h ∧ ∃ S, good x S ∧ primeCost S ≤ h

/-- A fixed-conductor count and the announced generating-point bound imply
the unfixed-conductor count. Each isomorphism class can appear at many loci. -/
theorem unfixed_count {X : Type*} {P : X → Type*} (g : ℕ)
    (height : ∀ x, P x → ℝ) (generating : ∀ x, P x → Prop) (stable : X → ℝ)
    (good : X → Finset (FinitePlace K) → Prop) (H : ℝ) (hH : 0 ≤ H) (B : ℕ)
    (input : GeneratingPointInput g height generating stable good)
    (fixedCount : ∀ S, primeCost S ≤ langConstant g (finrank ℚ K)*H →
      Finite {x : X // good x S} ∧ Nat.card {x : X // good x S} ≤ B) :
    let U := {x : X // ∃ p, generating x p ∧ height x p ≤ H}
    Finite U ∧ (Nat.card U : ℝ) ≤ 2^finrank ℚ K *
      Real.exp (2*(langConstant g (finrank ℚ K)*H)) * B := by
  classical
  let L := langConstant g (finrank ℚ K)
  have hL : 0 ≤ L := by dsimp [L,langConstant]; positivity
  let D := {s : Finset (FinitePlace K) // primeCost s ≤ L*H}
  let U := {x : X // ∃ p, generating x p ∧ height x p ≤ H}
  obtain ⟨fd,nd⟩ := Shafarevich.bad_reduction_sets K (L*H) (mul_nonneg hL hH)
  letI : Finite D := fd
  letI : Fintype D := Fintype.ofFinite D
  let F (s : D) := {x : X // good x s.val}
  letI : ∀ s, Finite (F s) := fun s => (fixedCount s.val s.property).1
  have cover (x : U) : ∃ s : D, good x.val s.val := by
    obtain ⟨p,hp,le⟩ := x.property
    obtain ⟨s,hs,cost⟩ := (input x.val p hp).2.2
    exact ⟨⟨s,cost.trans (mul_le_mul_of_nonneg_left le hL)⟩,hs⟩
  let f (x : U) : Σ s : D, F s := ⟨(cover x).choose,⟨x.val,(cover x).choose_spec⟩⟩
  have inj : Function.Injective f := fun _ _ e => Subtype.ext (congrArg (fun a : Σ s : D, F s => a.2.val) e)
  refine ⟨Finite.of_injective f inj,?_⟩
  have n : Nat.card U ≤ Nat.card D*B := calc
    _ ≤ _ := Nat.card_le_card_of_injective f inj
    _ = _ := Nat.card_sigma
    _ ≤ _ := (sum_le_sum fun s _ => (fixedCount s.val s.property).2).trans_eq (by simp [Nat.card_eq_fintype_card])
  calc
    (Nat.card U : ℝ) ≤ (Nat.card D : ℝ)*B := by exact_mod_cast n
    _ ≤ _ := mul_le_mul_of_nonneg_right nd (by positivity)

end ShafarevichCompanion
