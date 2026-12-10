/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Shafarevich.FieldCount
import Mathlib.Tactic

/-! # A logarithmic discriminant estimate for the number of embedded extensions -/

@[expose] public section
noncomputable section
namespace Shafarevich
open NumberField Module

private theorem box_envelope (D : ℕ) (hd : 2 ≤ D) (L : ℝ) (hL : 0 ≤ L) :
    let Δ := ⌊Real.exp L⌋₊
    let C := ⌈(Real.sqrt Δ * 2^D + 2)^D * 2^D⌉₊
    ((2*C+1:ℕ):ℝ)^(D+1)*D ≤ Real.exp (2*(D:ℝ)^3*(L+3)) := by
  let Δ := ⌊Real.exp L⌋₊
  let Y := (Real.sqrt Δ*2^D+2)^D*(2:ℝ)^D
  let b := (D:ℝ)*(L+D+3)
  have pos : 0 ≤ b := by dsimp [b]; positivity
  have r1 : 1 ≤ Real.exp L := Real.one_le_exp hL
  have sqroot : Real.sqrt Δ ≤ Real.exp L := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨(Real.exp_pos _).le,(Nat.floor_le (Real.exp_pos L).le).trans (by nlinarith [sq_nonneg (Real.exp L-1)])⟩
  have two : (2:ℝ)^D ≤ Real.exp D := by
    rw [show Real.exp (D:ℝ)=(Real.exp 1)^D by rw [← Real.exp_nat_mul,mul_one]]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
  have hbase : Real.sqrt Δ*2^D+2 ≤ Real.exp (L+D+2) := by
    have hmul := mul_le_mul sqroot two (by positivity) (Real.exp_pos _).le
    rw [← Real.exp_add] at hmul
    rw [Real.exp_add (L+D)]
    have z : 1 ≤ Real.exp (L+D) := Real.one_le_exp (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp 2) (Real.exp_pos (L+D)).le]
  have y : Y ≤ Real.exp b := calc
    _ ≤ Real.exp (L+D+2)^D * Real.exp D :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hbase _) two (by positivity) (by positivity)
    _ = _ := by rw [← Real.exp_nat_mul,← Real.exp_add]; dsimp [b]; ring_nf
  have big := Real.one_le_exp pos
  have width : 2*(⌈Y⌉₊:ℝ)+1 ≤ Real.exp (b+4) := by
    have ce := Nat.ceil_lt_add_one (show 0 ≤ Y by dsimp [Y]; positivity)
    rw [Real.exp_add]
    nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp 4) (Real.exp_pos b).le]
  change ((2*⌈Y⌉₊+1:ℕ):ℝ)^(D+1)*D ≤ _
  push_cast
  calc
    _ ≤ (Real.exp (b+4))^(D+1)*Real.exp D :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) width _) (by linarith [Real.add_one_le_exp (D:ℝ)]) (by positivity) (by positivity)
    _ = Real.exp (((D:ℝ)+1)*(b+4)+D) := by rw [← Real.exp_nat_mul,← Real.exp_add]; push_cast; rfl
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      dsimp [b]
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
      push_cast; apply sub_nonneg.mp; ring_nf; positivity

/-- Relative degree and absolute log-discriminant caps suffice for a uniform
count of actual intermediate fields in a fixed overfield. -/
theorem relative_field_count (K E : Type*) [Field K] [NumberField K] [Field E] [CharZero E]
    [Algebra K E] (M : ℕ) (hm : 1 ≤ M) (L : ℝ) (hL : 0 ≤ L) :
    let D := M*finrank ℚ K
    let S := {F : IntermediateField K E // ∃ h : FiniteDimensional K F,
      letI : NumberField F := @NumberField.mk _ _ inferInstance (Module.Finite.trans K F)
      finrank K F ≤ M ∧ Real.log |(discr F:ℝ)| ≤ L}
    Finite S ∧ (Nat.card S:ℝ) ≤ Real.exp (2*(D:ℝ)^3*(L+3)) := by
  classical
  let D := M*finrank ℚ K
  let Δ := ⌊Real.exp L⌋₊
  let S := {F : IntermediateField K E // ∃ h : FiniteDimensional K F,
    letI : NumberField F := @NumberField.mk _ _ inferInstance (Module.Finite.trans K F)
    finrank K F ≤ M ∧ Real.log |(discr F:ℝ)| ≤ L}
  let T := {F : IntermediateField ℚ E // ∃ h : FiniteDimensional ℚ F,
    letI : NumberField F := @NumberField.mk _ _ inferInstance h
    finrank ℚ F ≤ D ∧ |discr F| ≤ Δ}
  obtain ⟨ft,num⟩ := embedded_field_count E D Δ
  let f (F : S) : T := ⟨F.val.restrictScalars ℚ,by
    obtain ⟨hfin,deg,disc⟩ := F.property
    letI : NumberField F.val := @NumberField.mk _ _ inferInstance (Module.Finite.trans K F.val)
    refine ⟨inferInstanceAs (FiniteDimensional ℚ F.val),?_,?_⟩
    · change finrank ℚ F.val ≤ M*finrank ℚ K
      rw [← finrank_mul_finrank ℚ K F.val,mul_comm]
      exact Nat.mul_le_mul_right _ deg
    · change |discr F.val| ≤ (Δ:ℤ)
      have pos : 0 < |(discr F.val:ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero F.val)
      have e := (Real.log_le_iff_le_exp pos).mp disc
      have nat : (discr F.val).natAbs ≤ Δ := Nat.le_floor (by simpa using e)
      rw [← Int.natCast_natAbs]; exact_mod_cast nat⟩
  have inj : Function.Injective f := fun _ _ he => Subtype.ext (IntermediateField.restrictScalars_injective ℚ
    (congrArg (fun z : T => z.val) he))
  haveI : Finite S := Finite.of_injective f inj
  refine ⟨inferInstanceAs (Finite S),?_⟩
  by_cases large : 2 ≤ D
  · have n := (Nat.card_le_card_of_injective f inj).trans num
    let C := ⌈(Real.sqrt Δ*2^D+2)^D*(2:ℝ)^D⌉₊
    change Nat.card S ≤ (2*C+1)^(D+1)*D at n
    apply le_trans _ (box_envelope D large L hL)
    change (Nat.card S:ℝ) ≤ ((2*C+1:ℕ):ℝ)^(D+1)*D
    exact_mod_cast n
  · have one (F : S) : F.val.restrictScalars ℚ = ⊥ := by
      obtain ⟨h,deg,_⟩ := (f F).property
      have positive : 0 < finrank ℚ (f F).val := finrank_pos
      exact IntermediateField.finrank_eq_one_iff.mp (by change finrank ℚ (f F).val=1; omega)
    letI : Subsingleton S := ⟨fun x y => Subtype.ext (IntermediateField.restrictScalars_injective ℚ ((one x).trans (one y).symm))⟩
    have small : Nat.card S ≤ 1 := by simpa using Nat.card_le_card_of_injective (fun _ : S => ()) (fun _ _ _ => Subsingleton.elim _ _)
    exact (show (Nat.card S:ℝ) ≤ 1 by exact_mod_cast small).trans (Real.one_le_exp (by positivity))

end Shafarevich
