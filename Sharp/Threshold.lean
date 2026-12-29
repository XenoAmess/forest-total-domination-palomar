module

public import Sharp.Defs

@[expose] public section

/-! Positive normalized score requires a surplus of blocks without a popular choice. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Forest.Sharp

/-- The tangent estimate also works when there are no variable blocks. -/
theorem tangent_surplus {V : Type} {R : Finset V} {d : V → ℕ}
    {n t : ℕ} {B : ℝ} (ht : 0 < t) (htn : t ≤ n)
    (hb : B = (2*(n:ℝ)-t)/t) (hu : B ≤ 2916)
    (hd : ∀ x ∈ R, 0 < d x) (hbudget : (∑ x ∈ R, d x) + t ≤ n + R.card)
    (hr : 500 * (2*R.card) ≤ 501 * t) :
    (∑ x ∈ R, Real.log (d x)) ≤ t * Real.log B / 2 + 12*(t:ℝ)/1000 := by
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  have hn' : (t:ℝ) ≤ n := by exact_mod_cast htn
  have hl : 1 ≤ B := by rw [hb,le_div_iff₀ ht']; linarith
  have hpos : 0 < B := by linarith
  have htB : B * t = 2*(n:ℝ)-t := by rw [hb, div_mul_cancel₀ _ ht'.ne']
  have h0 : 0 ≤ Real.log B - 1 + 1/B := by
    have hh := Real.log_le_sub_one_of_pos (one_div_pos.mpr hpos)
    rw [Real.log_div one_ne_zero hpos.ne', Real.log_one] at hh
    linarith
  have h12 : Real.log B - 1 + 1/B ≤ 12 := by
    have hh := Real.log_le_log hpos (hu.trans (by norm_num : (2916:ℝ) ≤ 2^12))
    rw [Real.log_pow] at hh
    norm_num at hh
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
      one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) hl]
  have hcount : (R.card:ℝ) - t/2 ≤ (t:ℝ)/1000 := by
    have he : 500 * (2*(R.card:ℝ)) ≤ 501 * (t:ℝ) := by exact_mod_cast hr
    linarith
  have hex := (mul_le_mul_of_nonneg_right hcount h0).trans
    (mul_le_mul_of_nonneg_left h12 (show (0:ℝ) ≤ t/1000 by positivity))
  have hv : (∑ x ∈ R, (Real.log (d x) - Real.log B)) ≤
      ∑ x ∈ R, ((d x : ℝ) / B - 1) := by
    apply sum_le_sum
    intro x hx
    have hd' : 0 < (d x:ℝ) := by exact_mod_cast hd x hx
    rw [← Real.log_div hd'.ne' hpos.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hd' hpos)
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← sum_div] at hv
  have hsum : (∑ x ∈ R, (d x : ℝ)) + t ≤ (n:ℝ) + R.card := by exact_mod_cast hbudget
  have hb' : (∑ x ∈ R, (d x : ℝ)) / B ≤ (t:ℝ)/2 + ((R.card:ℝ) - t/2)*(1/B) := by
    rw [← div_eq_mul_one_div, div_le_iff₀ hpos, add_mul, div_mul_cancel₀ _ hpos.ne']
    linarith
  linarith only [hb',hv,hex]

theorem many_uncovered {V : Type} [Fintype V] {G : SimpleGraph V} {P R : Finset V} {t m : ℕ}
    (ht : MinSize G t) (hp : Pack G P) (hc : P.card = t) (hr : R ⊆ P)
    (hs : HasStats (Fintype.card V) t m) (h : 1/54 ≤ score (Fintype.card V) t m)
    (hw : Real.log (m:ℝ) ≤ (∑ x ∈ R, Real.log ((block G x).card : ℝ)) +
        (Fintype.card V:ℝ)/1000000 + (t:ℝ)/1000000) :
    501 * t < 500 * (2 * R.card) := by
  by_contra! hle
  obtain ⟨hb,hn⟩ := Sep.compact hs h
  have hr' := tangent_surplus hs.facts.1 hs.facts.2.1 rfl hb
    (fun x _ => block_pos ht x) (block_budget ht hp hc hr) hle
  have ht' : 0 < (t:ℝ) := by exact_mod_cast hs.facts.1
  have hn' : (Fintype.card V:ℝ) ≤ 1500 * (t:ℝ) := by exact_mod_cast hn
  rw [score, le_sub_iff_add_le, le_div_iff₀ ht'] at h
  linarith only [h,ht',hn',hr',hw]

end Forest.Sharp
