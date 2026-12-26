module

public import Forest.Basic

@[expose] public section

/-! An analytic budget bound for variable packing blocks. -/

noncomputable section
open Finset
open scoped Classical
namespace Forest

theorem log_ratio_bound : 2 * Real.log (4 / 3) ≤ Real.log (9 / 5) := by
  have h := Real.log_le_log (show (0 : ℝ) < (4 / 3) ^ 2 by norm_num)
    (show (4 / 3 : ℝ) ^ 2 ≤ 9 / 5 by norm_num)
  rw [Real.log_pow] at h
  norm_num at h
  exact h

/-- For integer degrees at least three the successive ratios of
\(d^2/(2d-1)\) are at most \(4/3\). -/
theorem log_degree_step {u : ℝ} (hu : 3 ≤ u) :
    4 * Real.log (u + 1) - 2 * Real.log (2 * (u + 1) - 1) ≤
    4 * Real.log u - 2 * Real.log (2 * u - 1) + Real.log (9 / 5) := by
  have hu0 : 0 < u := by linarith
  have hu1 : 0 < 2 * u - 1 := by linarith
  have hu2 : 0 < 2 * (u + 1) - 1 := by linarith
  have hcmp : (u + 1) ^ 2 * (2 * u - 1) ≤
      4 / 3 * (u ^ 2 * (2 * (u + 1) - 1)) := by
    linarith [mul_nonneg (show 0 ≤ 2 * u - 5 by linarith) (sq_nonneg u)]
  have h := Real.log_le_log (by positivity) hcmp
  rw [Real.log_mul (by positivity) hu1.ne',
      Real.log_mul (by norm_num) (by positivity),
      Real.log_mul (by positivity) hu2.ne', Real.log_pow, Real.log_pow] at h
  norm_num at h
  linarith only [h, log_ratio_bound]

/-- Local loss from using one number \(2d-1\) for an unpaired block.
Degree three gives equality. -/
theorem log_degree_bound {d : ℕ} (hd : 0 < d) :
    4 * Real.log d - 2 * Real.log (2 * (d : ℝ) - 1) ≤
    ((d : ℝ) - 1) * Real.log (9 / 5) := by
  by_cases h1 : d = 1
  · subst d
    norm_num
  by_cases h2 : d = 2
  · subst d
    have h := log_ratio_bound
    rw [show (4 / 3 : ℝ) = 2 ^ 2 / 3 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
    norm_num at h ⊢
    linarith
  have h3 : 3 ≤ d := by omega
  clear h1 h2 hd
  induction d, h3 using Nat.le_induction with
  | base =>
    rw [show (9 / 5 : ℝ) = 3 ^ 2 / 5 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    norm_num
    linarith
  | succ n hn ih =>
    have h := log_degree_step (u := n) (by exact_mod_cast hn)
    push_cast
    linarith only [ih, h]

theorem sum_log_tangent {V : Type} {S : Finset V} {f : V → ℝ} {B : ℝ}
    (hb : 0 < B) (hf : ∀ x ∈ S, 0 < f x) :
    (∑ x ∈ S, Real.log (f x)) - S.card * Real.log B ≤
    (∑ x ∈ S, f x) / B - S.card := by
  have h : ∑ x ∈ S, (Real.log (f x) - Real.log B) ≤
      ∑ x ∈ S, (f x / B - 1) := by
    apply sum_le_sum
    intro x hx
    rw [← Real.log_div (hf x hx).ne' hb.ne']
    exact Real.log_le_sub_one_of_pos (div_pos (hf x hx) hb)
  simpa only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← sum_div] using h

/-- Each block of A uses two of the t slots, each other variable block
uses one slot and the remaining slots receive a unit. The estimate keeps
the unpaired degree budget b explicit. -/
theorem mean_bound_budget {V : Type} {A R : Finset V} {d : V → ℕ} {n t m b : ℕ}
    (ht : 0 < t) (htn : t ≤ n) (hd : ∀ x ∈ R, 0 < d x) (ha : A ⊆ R)
    (hsize : A.card + R.card ≤ t) (hbudget : ∑ x ∈ R \ A, (d x - 1) ≤ b)
    (hsum : (∑ x ∈ R, d x) + (t - R.card) ≤ n)
    (hm : Real.log m ≤ ∑ x ∈ R, Real.log (d x)) :
    (t : ℝ) * score n t m ≤ (b : ℝ) * (Real.log (9 / 5) / 4) := by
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
  have ha' := sum_log_tangent (S := A) (f := fun x => (d x : ℝ)) hb
    (fun x hx => by exact_mod_cast hd x (ha hx))
  have hq' := sum_log_tangent (S := R \ A) (f := fun x => 2 * (d x : ℝ) - 1) hb
    (fun x hx => by
      have hd1 : (1 : ℝ) ≤ d x := by exact_mod_cast hd x (hq hx)
      linarith)
  have hone := Real.log_le_sub_one_of_pos (div_pos one_pos hb)
  rw [Real.log_div one_ne_zero hb.ne', Real.log_one] at hone
  have hpad : (0 : ℝ) ≤ t - (A.card : ℝ) - R.card := by linarith
  have hfill := mul_le_mul_of_nonneg_left hone hpad
  have hweights : (2 * (∑ x ∈ A, (d x : ℝ)) +
      (∑ x ∈ R \ A, (2 * (d x : ℝ) - 1)) + (t - (A.card : ℝ) - R.card)) / B ≤ t := by
    apply (div_le_iff₀ hb).mpr
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
    linarith only [hsum', bt, hcard]
  rw [add_div, add_div, mul_div_assoc, ← mul_one_div (t - (A.card : ℝ) - R.card) B]
    at hweights
  have hmean : 2 * (∑ x ∈ A, Real.log (d x)) +
      (∑ x ∈ R \ A, Real.log (2 * (d x : ℝ) - 1)) ≤ t * Real.log B := by
    linarith only [ha', hq', hweights, hfill, hcard, congrArg (· * Real.log B) hcard]
  have hcost : ∑ x ∈ R \ A, (4 * Real.log (d x) - 2 * Real.log (2 * (d x : ℝ) - 1)) ≤
      ∑ x ∈ R \ A, ((d x - 1 : ℕ) : ℝ) * Real.log (9 / 5) := by
    apply sum_le_sum
    intro x hx
    rw [Nat.cast_sub (hd x (hq hx)), Nat.cast_one]
    exact log_degree_bound (hd x (hq hx))
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← sum_mul, ← Nat.cast_sum] at hcost
  have hcap := mul_le_mul_of_nonneg_right
    (show ((∑ x ∈ R \ A, (d x - 1) : ℕ) : ℝ) ≤ b by exact_mod_cast hbudget)
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 9 / 5))
  change (t : ℝ) * (Real.log m / t - Real.log B / 2) ≤ _
  rw [mul_sub, mul_div_cancel₀ _ ht'.ne']
  linarith only [hmean, hcost, hcap, hm]

theorem mean_bound_strong {V : Type} {A R : Finset V} {d : V → ℕ} {n t m : ℕ}
    (ht : 0 < t) (htn : t ≤ n) (hd : ∀ x ∈ R, 0 < d x) (ha : A ⊆ R)
    (hsize : A.card + R.card ≤ t) (hbudget : ∑ x ∈ R \ A, (d x - 1) ≤ t - 2)
    (hsum : (∑ x ∈ R, d x) + (t - R.card) ≤ n)
    (hm : Real.log m ≤ ∑ x ∈ R, Real.log (d x)) :
    (t : ℝ) * score n t m ≤ ((t - 2 : ℕ) : ℝ) * (Real.log (9 / 5) / 4) :=
  mean_bound_budget ht htn hd ha hsize hbudget hsum hm

theorem mean_bound {V : Type} {A R : Finset V} {d : V → ℕ} {n t m : ℕ}
    (ht : 0 < t) (htn : t ≤ n) (hd : ∀ x ∈ R, 0 < d x) (ha : A ⊆ R)
    (hsize : A.card + R.card ≤ t) (hbudget : ∑ x ∈ R \ A, (d x - 1) ≤ t)
    (hsum : (∑ x ∈ R, d x) + (t - R.card) ≤ n)
    (hm : Real.log m ≤ ∑ x ∈ R, Real.log (d x)) :
    score n t m ≤ Real.log (9 / 5) / 4 :=
  le_of_mul_le_mul_left (mean_bound_budget ht htn hd ha hsize hbudget hsum hm)
    (by exact_mod_cast ht : 0 < (t : ℝ))

end Forest
