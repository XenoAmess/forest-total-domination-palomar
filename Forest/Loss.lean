module

public import Forest.Cut
public import Forest.Escape

@[expose] public section

/-! Tangent comparison at the density of the parent, with a uniform charge per cut. -/
noncomputable section
open Real
namespace Forest
namespace Sep
variable {n t m i j a b u w : ℕ} {z r : ℝ}

/-- A fixed positive score keeps the order linear in the optimum size. -/
theorem compact (hs : HasStats n t m) (h : 1/54 ≤ score n t m) :
    (2 * (n:ℝ) - t) / t ≤ 2916 ∧ n ≤ 1500*t := by
  have ht : 0 < (t:ℝ) := by exact_mod_cast hs.facts.1
  have hn : (t:ℝ) ≤ n := by exact_mod_cast hs.facts.2.1
  have hr : 0 < (2 * (n:ℝ) - t) / t := div_pos (by linarith) ht
  have he := (le_div_iff₀ (Real.sqrt_pos.mpr hr)).mp (h.trans (density hs).1)
  have hb : Real.sqrt ((2 * (n:ℝ) - t) / t) ≤ 54 := by linarith
  have hc := pow_le_pow_left₀ (Real.sqrt_nonneg _) hb 2
  rw [Real.sq_sqrt hr.le] at hc
  norm_num at hc
  refine ⟨hc,?_⟩
  have h1 := (div_le_iff₀ ht).mp hc
  exact_mod_cast (show (n:ℝ) ≤ 1500*t by linarith)

lemma cost (hl : 1 ≤ r) (hu : r ≤ 2916) (hz : z ≤ Real.log (9/5)/4) :
    Real.log 4 + 2*z + Real.log r - 1 + 3/r ≤ 10 := by
  rcases le_total r 3 with hr | hr
  · have hd : 3/r ≤ 3 := (div_le_iff₀ (by linarith : 0 < r)).mpr (by linarith)
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4),
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 9/5),
      Real.log_le_sub_one_of_pos (show 0 < r by linarith)]
  · have hd : 3/r ≤ 1 := (div_le_iff₀ (by linarith : 0 < r)).mpr (by linarith)
    have he : (4:ℝ)^2*(9/5)*2916^2 ≤ (21/20)^400 := by
      rw [show 400 = 20*20 by decide, pow_mul]
      exact le_trans (by norm_num : (4:ℝ)^2*(9/5)*2916^2 ≤ (53/20)^20)
        (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
    have hx := Real.log_le_log (by norm_num : (0:ℝ) < 4^2*(9/5)*2916^2)
      he
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow,Real.log_pow,Real.log_pow] at hx
    push_cast at hx
    linarith [Real.log_le_log (show 0 < r by linarith) hu,
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 21/20)]

lemma tangent (hs : HasStats n t m) (hr : 0 < r) (z : ℝ) :
    Real.log m ≤ t * (score n t m - z) + (z + Real.log r / 2) * t +
      ((2 * (n:ℝ) - t) / r - t) / 2 := by
  have ht : 0 < (t:ℝ) := by exact_mod_cast hs.facts.1
  have hn : (t:ℝ) ≤ n := by exact_mod_cast hs.facts.2.1
  let d := (2 * (n:ℝ) - t) / t
  have hd : 0 < d := div_pos (by linarith) ht
  have h := Real.log_le_sub_one_of_pos (div_pos hd hr)
  rw [Real.log_div hd.ne' hr.ne'] at h
  have he := mul_le_mul_of_nonneg_right h ht.le
  have hd' : d/r*t = (2 * (n:ℝ) - t) / r := by unfold d; field_simp
  rw [sub_mul,sub_mul,hd'] at he
  change Real.log m ≤ t * (Real.log m / t - Real.log d / 2 - z) + _ + _
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ ht.ne']
  linarith

/-- A single cut costs at most ten in logarithmic count units. -/
theorem cut_loss (hs : HasStats n t m) (ha : HasStats u i a) (hb : HasStats w j b)
    (h : 1/54 ≤ score n t m) (hz : z ≤ Real.log (9/5)/4)
    (he : (u+w = n ∧ i+j = t) ∨ (u+w = n+4 ∧ i+j = t+2)) (hm : m ≤ 4*(a*b)) :
    t * (score n t m - z) ≤ i * (score u i a - z) + j * (score w j b - z) + 10 := by
  have ht : 0 < (t:ℝ) := by exact_mod_cast hs.facts.1
  have hn : (t:ℝ) ≤ n := by exact_mod_cast hs.facts.2.1
  let r := (2*(n:ℝ)-t)/t
  have hl : 1 ≤ r := (le_div_iff₀ ht).mpr (by linarith)
  have hr : 0 < r := by linarith
  have hcost := cost hl (compact hs h).1 hz
  have hu := tangent ha hr z
  have hw := tangent hb hr z
  have hm' := Real.log_le_log (show (0:ℝ) < m by exact_mod_cast hs.facts.2.2)
    (show (m:ℝ) ≤ 4*(a*b) by exact_mod_cast hm)
  have hap : (0:ℝ) < a := by exact_mod_cast ha.facts.2.2
  have hbp : (0:ℝ) < b := by exact_mod_cast hb.facts.2.2
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul hap.ne' hbp.ne'] at hm'
  have h0 : t * (score n t m - z) = Real.log m - (z + Real.log r / 2) * t := by
    change (t:ℝ)*(Real.log m / t - Real.log r / 2 - z) = _
    rw [mul_sub,mul_sub,mul_div_cancel₀ _ ht.ne']; ring
  have hid : (2 * (n:ℝ) - t) / r = t := by
    have hp : 0 < 2*(n:ℝ)-t := by linarith
    unfold r; field_simp
  rcases he with ⟨hn',ht'⟩ | ⟨hn',ht'⟩
  · have h1 : (u:ℝ)+w = n := by exact_mod_cast hn'
    have h2 : (i:ℝ)+j = t := by exact_mod_cast ht'
    have eq : (2*(u:ℝ)-i)/r + (2*(w:ℝ)-j)/r = t := by
      rw [← add_div,show 2*(u:ℝ)-i+(2*w-j) = 2*n-t by linarith,hid]
    linarith only [h0,hu,hw,hm',eq,h2,congrArg (fun x => (z+Real.log r/2)*x) h2,
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  · have h1 : (u:ℝ)+w = n+4 := by exact_mod_cast hn'
    have h2 : (i:ℝ)+j = t+2 := by exact_mod_cast ht'
    have eq : (2*(u:ℝ)-i)/r + (2*(w:ℝ)-j)/r = (t:ℝ) + 2*(3/r) := by
      rw [← add_div,show 2*(u:ℝ)-i+(2*w-j) = (2*n-t)+6 by linarith,add_div,hid]; ring
    linarith only [h0,hu,hw,hm',eq,h2,congrArg (fun x => (z+Real.log r/2)*x) h2,hcost]
end Sep
end Forest
