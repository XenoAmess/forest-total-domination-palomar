module

public import Forest.Mean

@[expose] public section

/-! Bounds on the logarithmic score at large order relative to the
total domination number. -/

noncomputable section
open Finset
open scoped Classical
namespace Forest

variable {V : Type} {A R : Finset V} {d : V → ℕ} {n t m : ℕ}

theorem degree_tangent {S : Finset V} {y : ℝ} (hy : 0 < y)
    (hd : ∀ x ∈ S, 0 < d x) :
    (∑ x ∈ S, Real.log (d x)) - S.card * Real.log y ≤
    (∑ x ∈ S, (d x : ℝ)) / y - S.card := by
  have h : ∑ x ∈ S, (Real.log (d x) - Real.log y) ≤
      ∑ x ∈ S, ((d x : ℝ) / y - 1) := by
    apply sum_le_sum
    intro x hx
    have hpos : 0 < (d x : ℝ) := by exact_mod_cast hd x hx
    rw [← Real.log_div hpos.ne' hy.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hpos hy)
  simpa only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← sum_div] using h

/-- Use the tangent at B for the paired degrees and the padding units,
and the tangent at the square root of B for the unpaired degrees. -/
theorem density_sum_refined (ht : 0 < t) (htn : t ≤ n)
    (hd : ∀ x ∈ R, 0 < d x) (ha : A ⊆ R) (hsize : A.card + R.card ≤ t)
    (hsum : (∑ x ∈ R, d x) + (t - R.card) ≤ n)
    (hm : Real.log m ≤ ∑ x ∈ R, Real.log (d x)) :
    2 * (t : ℝ) * score n t m ≤
      ∑ x ∈ R \ A, (2 * (d x : ℝ) / Real.sqrt ((2 * (n : ℝ) - t) / t) - 1 -
        1 / ((2 * (n : ℝ) - t) / t)) := by
  let B : ℝ := (2 * (n : ℝ) - t) / t
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have htn' : (t : ℝ) ≤ n := by exact_mod_cast htn
  have hb : 0 < B := div_pos (by linarith) ht'
  have bt : (t : ℝ) * B = 2 * (n : ℝ) - t := by
    dsimp [B]
    field_simp
  have hq : R \ A ⊆ R := sdiff_subset
  have hcard : ((R \ A).card : ℝ) + A.card = R.card := by
    exact_mod_cast card_sdiff_add_card_eq_card ha
  have hsize' : (A.card : ℝ) + R.card ≤ t := by exact_mod_cast hsize
  have hsum' : (∑ x ∈ R, (d x : ℝ)) + (t - (R.card : ℝ)) ≤ n := by
    have h : ((∑ x ∈ R, d x : ℕ) : ℝ) + ((t - R.card : ℕ) : ℝ) ≤ n := by
      exact_mod_cast hsum
    rw [Nat.cast_sub (by omega : R.card ≤ t), Nat.cast_sum] at h
    exact h
  rw [← sum_sdiff ha] at hsum' hm
  have ha' := degree_tangent (S := A) (d := d) hb (fun x hx => hd x (ha hx))
  have hq' := degree_tangent (S := R \ A) (d := d) (Real.sqrt_pos.mpr hb)
    (fun x hx => hd x (hq hx))
  rw [Real.log_sqrt hb.le] at hq'
  have hone := Real.log_le_sub_one_of_pos (div_pos one_pos hb)
  rw [Real.log_div one_ne_zero hb.ne', Real.log_one] at hone
  have hpad : (0 : ℝ) ≤ t - (A.card : ℝ) - R.card := by linarith
  have hfill := mul_le_mul_of_nonneg_left hone hpad
  have hweights : (2 * (∑ x ∈ A, (d x : ℝ)) + (t - (A.card : ℝ) - R.card) +
      (R \ A).card) / B ≤ t := by
    have hqsum : ((R \ A).card : ℝ) ≤ ∑ x ∈ R \ A, (d x : ℝ) := by
      have h : (R \ A).card ≤ ∑ x ∈ R \ A, d x := by
        rw [card_eq_sum_ones]
        exact sum_le_sum fun x hx => hd x (hq hx)
      exact_mod_cast h
    apply (div_le_iff₀ hb).mpr
    linarith only [hsum', bt, hcard, hqsum]
  rw [add_div, add_div, mul_div_assoc, ← mul_one_div (t - (A.card : ℝ) - R.card) B,
      ← mul_one_div ((R \ A).card : ℝ) B] at hweights
  change 2 * (t : ℝ) * (Real.log m / t - Real.log B / 2) ≤
    ∑ x ∈ R \ A, (2 * (d x : ℝ) / Real.sqrt B - 1 - 1 / B)
  rw [mul_assoc, mul_sub, mul_div_cancel₀ _ ht'.ne', sum_sub_distrib, sum_sub_distrib,
      ← sum_div, ← mul_sum, mul_div_assoc, sum_const, nsmul_eq_mul, mul_one,
      sum_const, nsmul_eq_mul]
  linarith only [ha', hq', hm, hweights, hfill, hcard, congrArg (· * Real.log B) hcard]

theorem density_sum (ht : 0 < t) (htn : t ≤ n)
    (hd : ∀ x ∈ R, 0 < d x) (ha : A ⊆ R) (hsize : A.card + R.card ≤ t)
    (hsum : (∑ x ∈ R, d x) + (t - R.card) ≤ n)
    (hm : Real.log m ≤ ∑ x ∈ R, Real.log (d x)) :
    2 * (t : ℝ) * score n t m ≤
      ∑ x ∈ R \ A, (2 * (d x : ℝ) / Real.sqrt ((2 * (n : ℝ) - t) / t) - 1) := by
  refine (density_sum_refined ht htn hd ha hsize hsum hm).trans ?_
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have htn' : (t : ℝ) ≤ n := by exact_mod_cast htn
  have hb : 0 < (2 * (n : ℝ) - t) / t := div_pos (by linarith) ht'
  exact sum_le_sum fun _ _ => sub_le_self _ (by positivity)

theorem density_bound (ht : 0 < t) (htn : t ≤ n)
    (hd : ∀ x ∈ R, 0 < d x) (ha : A ⊆ R) (hsize : A.card + R.card ≤ t)
    (hbudget : ∑ x ∈ R \ A, (d x - 1) ≤ t - 2)
    (hsum : (∑ x ∈ R, d x) + (t - R.card) ≤ n)
    (hm : Real.log m ≤ ∑ x ∈ R, Real.log (d x)) :
    score n t m ≤ 2 / Real.sqrt ((2 * (n : ℝ) - t) / t) := by
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have hq : R \ A ⊆ R := sdiff_subset
  have hdegree : ∑ x ∈ R \ A, d x ≤ 2 * t := by
    have heq : ∑ x ∈ R \ A, d x = ∑ x ∈ R \ A, (d x - 1 + 1) :=
      sum_congr rfl fun x hx => (Nat.sub_add_cancel (hd x (hq hx))).symm
    rw [heq, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
    have := card_le_card hq
    omega
  have hdegree' : (∑ x ∈ R \ A, (d x : ℝ)) ≤ 2 * t := by exact_mod_cast hdegree
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 * t by positivity)
  refine (density_sum ht htn hd ha hsize hsum hm).trans ?_
  rw [sum_sub_distrib, ← sum_div, ← mul_sum, sum_const, nsmul_eq_mul, mul_one,
      ← mul_div_assoc]
  apply le_trans (sub_le_self _ (Nat.cast_nonneg _))
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  linarith

/-- A positive score forces at least one unpaired degree to be
strictly larger than half the square root of B. -/
theorem density_positive (ht : 0 < t) (htn : t ≤ n)
    (hd : ∀ x ∈ R, 0 < d x) (ha : A ⊆ R) (hsize : A.card + R.card ≤ t)
    (hbudget : ∑ x ∈ R \ A, (d x - 1) ≤ t - 2)
    (hsum : (∑ x ∈ R, d x) + (t - R.card) ≤ n)
    (hm : Real.log m ≤ ∑ x ∈ R, Real.log (d x)) (hpos : 0 < score n t m) :
    (2 * (n : ℝ) - t) / t < 4 * (t : ℝ) ^ 2 := by
  let B : ℝ := (2 * (n : ℝ) - t) / t
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have htn' : (t : ℝ) ≤ n := by exact_mod_cast htn
  have hb : 0 < B := div_pos (by linarith) ht'
  have hsumpos := lt_of_lt_of_le (mul_pos (by positivity) hpos)
    (density_sum ht htn hd ha hsize hsum hm)
  rw [show 4 * (t : ℝ) ^ 2 = (2 * (t : ℝ)) ^ 2 by ring, ← Real.sqrt_lt' (by positivity)]
  by_contra! hnot
  apply (not_le_of_gt hsumpos)
  apply sum_nonpos
  intro x hx
  have hdx : d x - 1 ≤ t - 2 :=
    le_trans (single_le_sum (f := fun y => d y - 1) (fun _ _ => Nat.zero_le _) hx) hbudget
  have hxt : (d x : ℝ) ≤ t := by exact_mod_cast (show d x ≤ t by omega)
  rw [sub_nonpos, div_le_iff₀ (Real.sqrt_pos.mpr hb), one_mul]
  linarith

/-- Absorb the first unit of every unpaired degree by retaining the
term 1/B and using the nonnegativity of the square of 1 − 1/√B. -/
theorem density_sharp (ht : 0 < t) (htn : t ≤ n)
    (hd : ∀ x ∈ R, 0 < d x) (ha : A ⊆ R) (hsize : A.card + R.card ≤ t)
    (hbudget : ∑ x ∈ R \ A, (d x - 1) ≤ t - 2)
    (hsum : (∑ x ∈ R, d x) + (t - R.card) ≤ n)
    (hm : Real.log m ≤ ∑ x ∈ R, Real.log (d x)) :
    score n t m ≤ 1 / Real.sqrt ((2 * (n : ℝ) - t) / t) := by
  let B : ℝ := (2 * (n : ℝ) - t) / t
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have htn' : (t : ℝ) ≤ n := by exact_mod_cast htn
  have hb : 0 < B := div_pos (by linarith) ht'
  have hs := sq_nonneg (1 - 1 / Real.sqrt B)
  rw [sub_sq, div_pow, Real.sq_sqrt hb.le, one_pow] at hs
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 * t by positivity)
  refine (density_sum_refined ht htn hd ha hsize hsum hm).trans ?_
  calc
    ∑ x ∈ R \ A, (2 * (d x : ℝ) / Real.sqrt B - 1 - 1 / B) ≤
        ∑ x ∈ R \ A, 2 * ((d x - 1 : ℕ) : ℝ) / Real.sqrt B := by
      apply sum_le_sum
      intro x hx
      rw [Nat.cast_sub (hd x (mem_sdiff.mp hx).1), Nat.cast_one, mul_sub, sub_div,
        mul_div_assoc 2 1]
      linarith only [hs]
    _ ≤ 2 * (t : ℝ) * (1 / Real.sqrt B) := by
      rw [← sum_div, ← mul_sum, ← Nat.cast_sum, ← mul_div_assoc, mul_one]
      have hdeg : ((∑ x ∈ R \ A, (d x - 1) : ℕ) : ℝ) ≤ t := by
        exact_mod_cast hbudget.trans (Nat.sub_le t 2)
      exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

end Forest
