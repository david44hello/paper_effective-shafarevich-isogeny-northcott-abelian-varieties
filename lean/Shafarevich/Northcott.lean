/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Shafarevich.HeightBox
import Mathlib.Tactic

/-! # Quantitative Northcott bounds for projective Weil heights -/

@[expose] public section
noncomputable section
namespace Shafarevich
open NumberField Height Module Finset
variable (K : Type*) [Field K] [NumberField K]

private theorem affine_count (R : ℝ) (hR : 0 ≤ R) :
    let S := {x : K // mulHeight₁ x ≤ R}
    Finite S ∧ Nat.card S ≤ (⌊R⌋₊+1) * (⌊2*R⌋₊+1)^finrank ℚ K := by
  classical
  let m := ⌊2*R⌋₊+1
  have large : 2*R < m := by dsimp [m]; push_cast; exact Nat.lt_floor_add_one _
  let T := {a : 𝓞 K // ∀ w : InfinitePlace K, w (a:K) ≤ R}
  obtain ⟨finite,card⟩ := integral_box_count K R m (Nat.succ_pos _) large
  let S := {x : K // mulHeight₁ x ≤ R}
  have ex (x : S) : ∃ q : Fin (⌊R⌋₊+1) × T, q.1.val ≠ 0 ∧ (q.1.val:K)*x.val=q.2.val := by
    obtain ⟨n,hn,a,e,hd,ha⟩ := height_box x.val
    exact ⟨(⟨n,Nat.lt_succ_of_le (Nat.le_floor (hd.trans x.property))⟩,⟨a,fun w => (ha w).trans x.property⟩),hn,e⟩
  let f (x : S) := (ex x).choose
  have inj : Function.Injective f := by
    intro x y eq
    have hx := (ex x).choose_spec
    have hy := (ex y).choose_spec
    change (f x).1.val ≠ 0 ∧ ((f x).1.val:K)*x.val=(f x).2.val at hx
    change (f y).1.val ≠ 0 ∧ ((f y).1.val:K)*y.val=(f y).2.val at hy
    rw [eq] at hx
    exact Subtype.ext (mul_left_cancel₀ (by exact_mod_cast hx.1 : ((f y).1.val:K) ≠ 0) (hx.2.trans hy.2.symm))
  refine ⟨Finite.of_injective f inj,(Nat.card_le_card_of_injective f inj).trans ?_⟩
  rw [Nat.card_prod,Nat.card_fin]
  exact Nat.mul_le_mul_left _ card

/-- A direct box bound, with R the relative multiplicative height. -/
theorem projective_box_count (N : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    let S := {P : Projectivization K (Fin (N+1) → K) // P.mulHeight ≤ R}
    Finite S ∧ Nat.card S ≤ (N+1)*((⌊R⌋₊+1)*(⌊2*R⌋₊+1)^finrank ℚ K)^N := by
  classical
  let S := {P : Projectivization K (Fin (N+1) → K) // P.mulHeight ≤ R}
  let A := {x : K // mulHeight₁ x ≤ R}
  obtain ⟨finite,card⟩ := affine_count K R hR
  have ex (P : S) : ∃ i, P.val.rep i ≠ 0 := by
    by_contra! e
    exact P.val.rep_nonzero (funext e)
  let i (P : S) := (ex P).choose
  let v (P : S) (j : Fin (N+1)) := P.val.rep j/P.val.rep (i P)
  have le (P : S) j : mulHeight₁ (v P j) ≤ R := by
    dsimp only [v]; rw [mulHeight₁_div_eq_mulHeight]
    have e : P.val.rep ∘ ![j,i P] = ![P.val.rep j,P.val.rep (i P)] := by funext a; fin_cases a <;> rfl
    rw [← e]
    have hp : mulHeight P.val.rep = P.val.mulHeight := (Projectivization.mulHeight_mk P.val.rep_nonzero).symm.trans
      (congrArg Projectivization.mulHeight P.val.mk_rep)
    exact (mulHeight_comp_le ..).trans (hp ▸ P.property)
  let f (P : S) : Fin (N+1) × (Fin N → A) := (i P,fun j => ⟨v P ((i P).succAbove j),le _ _⟩)
  have injective : Function.Injective f := by
    intro P Q eq
    have same : i P=i Q := congrArg Prod.fst eq
    have coords (j : Fin N) : v P ((i P).succAbove j)=v Q ((i Q).succAbove j) :=
      congrArg Subtype.val (congrFun (congrArg Prod.snd eq) j)
    have all (j : Fin (N+1)) : v P j=v Q j := by
      obtain rfl | ⟨k,rfl⟩ := (i P).eq_self_or_eq_succAbove j
      · have nzP : P.val.rep (i P)≠0 := (ex P).choose_spec
        have nzQ : Q.val.rep (i Q)≠0 := (ex Q).choose_spec
        calc v P (i P) = 1 := div_self nzP
             _ = v Q (i Q) := (div_self nzQ).symm
             _ = v Q (i P) := congrArg _ same.symm
      · exact (coords k).trans (congrArg (fun t : Fin (N+1) => v Q (t.succAbove k)) same.symm)
    apply Subtype.ext
    rw [← P.val.mk_rep,← Q.val.mk_rep,Projectivization.mk_eq_mk_iff']
    refine ⟨P.val.rep (i P)/Q.val.rep (i Q),funext fun j => ?_⟩
    have h := (div_eq_div_iff (ex P).choose_spec (ex Q).choose_spec).mp (all j)
    change _ * Q.val.rep j=P.val.rep j
    calc
      _ = (P.val.rep (i P)*Q.val.rep j)/Q.val.rep (i Q) := by ring
      _ = _ := (div_eq_iff (ex Q).choose_spec).mpr ((mul_comm ..).trans h.symm)
  refine ⟨Finite.of_injective f injective,(Nat.card_le_card_of_injective f injective).trans ?_⟩
  rw [Nat.card_prod,Nat.card_fin,Nat.card_fun,Nat.card_fin]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left card _)

/-- The explicit estimate of Paper A for actual projective points of a number
field. Dividing the relative log height by the field degree gives the absolute
logarithmic Weil height with the sup norm at every infinite place. -/
theorem projective_northcott (N : ℕ) (hN : 1 ≤ N) (H : ℝ) (hH : 1 ≤ H) :
    let S := {P : Projectivization K (Fin (N+1) → K) // P.logHeight / finrank ℚ K ≤ H}
    Finite S ∧ (Nat.card S : ℝ) ≤ Real.exp (2*N*(finrank ℚ K:ℝ)^2*(H+3)) := by
  classical
  let d := finrank ℚ K
  let R := Real.exp ((d:ℝ)*H)
  let P := Projectivization K (Fin (N+1) → K)
  let S := {p : P // p.logHeight / d ≤ H}
  let T := {p : P // p.mulHeight ≤ R}
  have dpos : 0 < d := finrank_pos
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast dpos
  have dd : 0 < (d:ℝ) := by positivity
  have r1 : 1 ≤ R := Real.one_le_exp (mul_nonneg dd.le (by linarith))
  obtain ⟨finite,count⟩ := projective_box_count K N R (by positivity : 0 ≤ Real.exp _)
  let f (p : S) : T := ⟨p.val,by
    apply Real.log_le_log_iff (p.val.mulHeight_pos) (Real.exp_pos _)|>.mp
    rw [Real.log_exp,← Projectivization.logHeight_eq_log_mulHeight,mul_comm]
    exact (div_le_iff₀ dd).mp p.property⟩
  have inj : Function.Injective f := fun _ _ eq => Subtype.ext (congrArg (fun q : T => q.val) eq)
  refine ⟨Finite.of_injective f inj,?_⟩
  have discrete := (Nat.card_le_card_of_injective f inj).trans count
  have scalar : ((⌊R⌋₊+1:ℕ):ℝ) * ((⌊2*R⌋₊+1:ℕ):ℝ)^d ≤ Real.exp ((d+1:ℝ)*((d:ℝ)*H)+1+2*d) := by
    push_cast
    have den : (⌊R⌋₊:ℝ)+1 ≤ Real.exp 1 * R := calc
      _ ≤ 2*R := by linarith [Nat.floor_le (by linarith : 0 ≤ R)]
      _ ≤ _ := by gcongr; linarith [Real.add_one_le_exp (1:ℝ)]
    have num : (⌊2*R⌋₊:ℝ)+1 ≤ Real.exp 2 * R := calc
      _ ≤ 3*R := by linarith [Nat.floor_le (by linarith : 0 ≤ 2*R)]
      _ ≤ _ := by gcongr; linarith [Real.add_one_le_exp (2:ℝ)]
    calc
      _ ≤ (Real.exp 1*R)*(Real.exp 2*R)^d := by gcongr
      _ = _ := by
        dsimp [R]; rw [← Real.exp_add,← Real.exp_add,← Real.exp_nat_mul,← Real.exp_add]; congr 1; ring
  have pref : (N:ℝ)+1 ≤ Real.exp N := Real.add_one_le_exp _
  calc
    (Nat.card S:ℝ) ≤ ((N+1)*((⌊R⌋₊+1)*(⌊2*R⌋₊+1)^d)^N:ℕ) := by exact_mod_cast discrete
    _ ≤ Real.exp N*(Real.exp ((d+1:ℝ)*((d:ℝ)*H)+1+2*d))^N := by push_cast at scalar ⊢; gcongr
    _ = Real.exp ((N:ℝ)+N*((d+1:ℝ)*(d*H)+1+2*d)) := by rw [← Real.exp_nat_mul,← Real.exp_add]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      change _ ≤ 2*(N:ℝ)*(d:ℝ)^2*(H+3)
      have key : 1+((d+1:ℝ)*(d*H)+1+2*d) ≤ 2*(d:ℝ)^2*(H+3) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr d1) (mul_nonneg dd.le (show 0 ≤ H by linarith)),sq_nonneg ((d:ℝ)-1)]
      nlinarith [mul_le_mul_of_nonneg_left key (show 0 ≤ (N:ℝ) by positivity)]

end Shafarevich
