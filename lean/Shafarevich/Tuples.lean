/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
Positive-integer tuple counting bound.
-/
module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

@[expose] public section

namespace PositiveTupleCount

/-- Admissible positive tuples of length `D` with entries in `{1, …, M}`
(represented as `x : Fin D → Fin M` with `i`-th entry `(x i).val + 1`)
whose product is at most `M`. Handles `D = 0` and `M = 0`. -/
def admissibleTuples (D M : ℕ) : Finset (Fin D → Fin M) :=
  Finset.univ.filter fun x => ∏ i : Fin D, ((x i).val + 1) ≤ M

/-- For any positive tuple `x : Fin D → ℕ` whose product is at most `M`,
every coordinate is automatically at most `M`. -/
lemma entry_le_of_prod_le {D M : ℕ} {x : Fin D → ℕ}
    (hpos : ∀ i, 1 ≤ x i) (hprod : ∏ i : Fin D, x i ≤ M) (i : Fin D) :
    x i ≤ M :=
  le_trans (Finset.single_le_prod (fun j _ => hpos j) (Finset.mem_univ i)) hprod

private lemma sum_inv_sq_range_succ (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (1 : ℚ) / ((k : ℚ) + 1) ^ 2 ≤ 2 - 1 / ((n : ℚ) + 1) := by
  induction n with
  | zero =>
    simp
    norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have h1 : (0 : ℚ) < (n : ℚ) + 1 := by positivity
    have h2 : (0 : ℚ) < (n : ℚ) + 1 + 1 := by positivity
    have hdiff :
        (1 : ℚ) / (((n : ℚ) + 1) * ((n : ℚ) + 1 + 1) ^ 2) =
          (2 - 1 / ((n : ℚ) + 1 + 1)) -
            ((2 - 1 / ((n : ℚ) + 1)) + 1 / ((n : ℚ) + 1 + 1) ^ 2) := by
      field_simp
      ring
    have hnonneg : (0 : ℚ) ≤ 1 / (((n : ℚ) + 1) * ((n : ℚ) + 1 + 1) ^ 2) := by positivity
    linarith

private lemma sum_inv_sq_fin_le (M : ℕ) :
    ∑ k : Fin M, (1 : ℚ) / (((k.val + 1 : ℕ) : ℚ) ^ 2) ≤ 2 := by
  cases M with
  | zero =>
    simp
  | succ n =>
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (1 : ℚ) / (((k + 1 : ℕ) : ℚ) ^ 2))]
    have hle := sum_inv_sq_range_succ n
    have hpos : (0 : ℚ) ≤ 1 / ((n : ℚ) + 1) := by positivity
    simpa [Nat.cast_add, Nat.cast_one] using le_trans hle (by linarith)

/-- The number of positive `D`-tuples with product at most `M` is at most `2 ^ D * M ^ 2`. -/
theorem card_admissibleTuples_le (D M : ℕ) :
    (admissibleTuples D M).card ≤ 2 ^ D * M ^ 2 := by
  have hq : ((admissibleTuples D M).card : ℚ) ≤ ((2 ^ D * M ^ 2 : ℕ) : ℚ) := by
    calc
      ((admissibleTuples D M).card : ℚ)
          = ∑ _x ∈ admissibleTuples D M, (1 : ℚ) := by
              simp
      _ ≤ ∑ x ∈ admissibleTuples D M,
            (M : ℚ) ^ 2 * ∏ i : Fin D, ((1 : ℚ) / (((x i).val + 1 : ℕ) : ℚ) ^ 2) := by
              apply Finset.sum_le_sum
              intro x hx
              have hprod_nat : ∏ i : Fin D, ((x i).val + 1) ≤ M :=
                (Finset.mem_filter.mp hx).2
              set p : ℚ := ∏ i : Fin D, (((x i).val + 1 : ℕ) : ℚ)
              have hp_pos : 0 < p :=
                Finset.prod_pos fun i _ => by positivity
              have hp_le : p ≤ (M : ℚ) := by
                have hcast : ((∏ i : Fin D, ((x i).val + 1) : ℕ) : ℚ) ≤ (M : ℚ) := by
                  exact_mod_cast hprod_nat
                simpa [p, Nat.cast_prod] using hcast
              have hp_sq : p ^ 2 ≤ (M : ℚ) ^ 2 := by
                nlinarith
              have hprod_eq :
                  (∏ i : Fin D, ((1 : ℚ) / (((x i).val + 1 : ℕ) : ℚ) ^ 2)) = 1 / p ^ 2 := by
                rw [Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_pow]
              rw [hprod_eq]
              have hmul : p ^ 2 * (1 / p ^ 2) ≤ (M : ℚ) ^ 2 * (1 / p ^ 2) :=
                mul_le_mul_of_nonneg_right hp_sq (by positivity)
              rwa [mul_one_div_cancel (pow_ne_zero 2 hp_pos.ne')] at hmul
      _ ≤ ∑ x : Fin D → Fin M,
            (M : ℚ) ^ 2 * ∏ i : Fin D, ((1 : ℚ) / (((x i).val + 1 : ℕ) : ℚ) ^ 2) := by
              apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              intro x _ _
              exact mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => by positivity)
      _ = (M : ℚ) ^ 2 *
            ∑ x : Fin D → Fin M, ∏ i : Fin D, ((1 : ℚ) / (((x i).val + 1 : ℕ) : ℚ) ^ 2) := by
              rw [← Finset.mul_sum]
      _ = (M : ℚ) ^ 2 *
            ∏ _i : Fin D, ∑ k : Fin M, ((1 : ℚ) / (((k.val + 1 : ℕ) : ℚ) ^ 2)) := by
              congr 1
              exact (Fintype.prod_sum
                fun (_ : Fin D) (k : Fin M) => (1 : ℚ) / (((k.val + 1 : ℕ) : ℚ) ^ 2)).symm
      _ ≤ (M : ℚ) ^ 2 * ∏ _i : Fin D, (2 : ℚ) := by
              apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
              apply Finset.prod_le_prod₀
              · intro _ _
                exact Finset.sum_nonneg fun _ _ => by positivity
              · intro _ _
                exact sum_inv_sq_fin_le M
      _ = ((2 ^ D * M ^ 2 : ℕ) : ℚ) := by
              simp
              ring
  exact_mod_cast hq

end PositiveTupleCount
