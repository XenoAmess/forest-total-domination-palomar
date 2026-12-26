module

public import Forest.Packing
public import Forest.Counting
public import Forest.Degrees
public import Forest.Example
public import Forest.Hole
public import Forest.Fan
public import Forest.Mean

@[expose] public section

/-!
# Global bounds and strict improvement

The normalized value is the exponential of score. All graphs in the
optimization domain have a positive minimum size and a feasible set.
-/
noncomputable section
open Finset Real
open scoped Classical
namespace Forest

variable {n t m : ℕ} {V : Type} [Fintype V] {G : SimpleGraph V}

theorem feasible (ht : MinSize G t) :
    t ≤ Fintype.card V ∧ 0 < (sols G t).card := by
  obtain ⟨D, hd, hc⟩ := ht.1
  exact ⟨hc ▸ card_le_univ D, card_pos.mpr ⟨D, mem_sols.mpr ⟨hd, hc⟩⟩⟩

theorem HasStats.facts (hs : HasStats n t m) : 0 < t ∧ t ≤ n ∧ 0 < m := by
  obtain ⟨V, i, G, _, rfl, ht, h, rfl⟩ := hs
  exact ⟨ht, feasible h⟩

def values : Set ℝ := {z | ∃ n t m, HasStats n t m ∧ score n t m = z}
def L : ℝ := sSup values

theorem upper (hs : HasStats n t m) :
    (t : ℝ) * score n t m ≤ ((t - 2 : ℕ) : ℝ) * (Real.log (9 / 5) / 4) := by
  obtain ⟨V, i, G, hg, rfl, ht0, ht, rfl⟩ := hs
  obtain ⟨P, hp, hc⟩ := exists_pack hg ht
  obtain ⟨A, ha, hsize, hbudget⟩ := pruning hg ht hp hc
  exact mean_bound_strong ht0 (feasible ht).1
    (fun x _ => (block_card_eq_degree x (G := G)) ▸ block_pos ht x)
    ha hsize hbudget (sum_degree_le ht hp hc) (log_card_le_sum ht hp hc)

theorem cap (hs : HasStats n t m) : score n t m ≤ Real.log (9 / 5) / 4 := by
  have ht : 0 < (t : ℝ) := by exact_mod_cast hs.facts.1
  apply le_of_mul_le_mul_left _ ht
  exact (upper hs).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.sub_le _ _)) (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)))

theorem bounded : Real.log (9 / 5) / 4 ∈ upperBounds values := by
  rintro _ ⟨n,t,m,h,rfl⟩
  exact cap h

theorem score_le (hs : HasStats n t m) : score n t m ≤ L :=
  le_csSup ⟨_, bounded⟩ ⟨n,t,m,hs,rfl⟩

theorem positive_example : ∃ m, HasStats 19 12 m ∧ 0 < score 19 12 m := by
  obtain ⟨m, h, hm⟩ := example19
  have h₁ : ((2 * (19:ℝ) - 12) / 12) ^ 6 < (m : ℝ) :=
    lt_of_lt_of_le (by norm_num : ((2 * (19:ℝ) - 12) / 12) ^ 6 < 105) (by exact_mod_cast hm)
  have h₂ := Real.log_lt_log (by norm_num) h₁
  rw [Real.log_pow] at h₂
  refine ⟨m, h, ?_⟩
  unfold score
  norm_num at h₂ ⊢
  linarith

theorem L_bounds : 0 < L ∧ L ≤ Real.log (9 / 5) / 4 := by
  obtain ⟨m, h, hp⟩ := positive_example
  exact ⟨hp.trans_le (score_le h), csSup_le ⟨_, 19, 12, m, h, rfl⟩ bounded⟩

theorem multiple (ht : 0 < t) (hn : t ≤ n) (hm : 0 < m) (hs : 0 < score n t m) :
    1 < m := by
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  have hn' : (t:ℝ) ≤ n := by exact_mod_cast hn
  have hB := Real.log_nonneg (show 1 ≤ (2 * (n:ℝ) - t) / t by
    rw [le_div_iff₀ ht']; linarith)
  by_contra! h
  have he : m = 1 := by omega
  simp [score, he] at hs
  linarith

theorem doubling (ht : 0 < t) (hm : 0 < m) {j : ℕ} (hj : m^2 < j) :
    score n t m < score (2*n) (2*t) j := by
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hj' := Real.log_lt_log (by positivity : 0 < (m:ℝ)^2) (show (m:ℝ)^2 < j by exact_mod_cast hj)
  rw [Real.log_pow] at hj'
  unfold score
  push_cast at hj' ⊢
  rw [show (2 * (2 * (n:ℝ)) - 2 * t) / (2 * t) = (2 * n - t) / t by field_simp]
  gcongr 1
  rw [div_lt_div_iff₀ ht' (by positivity)]
  nlinarith [mul_lt_mul_of_pos_right hj' ht']

theorem improve (hs : HasStats n t m) (h : 0 < score n t m) :
    ∃ j, HasStats (2*n) (2*t) j ∧ m^2 < j ∧ score n t m < score (2*n) (2*t) j := by
  obtain ⟨V, i, G, hg, rfl, ht0, ht, rfl⟩ := hs
  obtain ⟨htn, hm⟩ := feasible ht
  obtain ⟨P, hp, hc⟩ := exists_pack hg ht
  obtain ⟨b, hb, hn⟩ := outside hg ht hp hc (lt_of_not_ge fun hle =>
    h.not_ge (few_free ht ht0 hp hc hle))
  obtain ⟨j, hj, hj'⟩ := bridge hg ht0 hp hc hn (single_hole hg ht hp hc hb hn)
    (multiple ht0 htn hm h)
  exact ⟨j, hj', hj, doubling ht0 hm hj⟩

theorem nonattainment (hs : HasStats n t m) : score n t m < L := by
  rcases le_or_gt (score n t m) 0 with h | h
  · exact h.trans_lt L_bounds.1
  obtain ⟨j, hj, _, hl⟩ := improve hs h
  exact hl.trans_le (score_le hj)

theorem normalized_supremum : IsLUB (Real.exp '' values) (Real.exp L) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨_, ⟨n,t,m,h,rfl⟩, rfl⟩
    exact Real.exp_le_exp.mpr (score_le h)
  · intro b hb
    obtain ⟨m, hm, _⟩ := positive_example
    have hm' : score 19 12 m ∈ values := ⟨19,12,m,hm,rfl⟩
    have hb' : 0 < b := (Real.exp_pos _).trans_le (hb (Set.mem_image_of_mem _ hm'))
    apply (Real.le_log_iff_exp_le hb').mp
    exact csSup_le ⟨_,hm'⟩ fun x hx =>
      (Real.le_log_iff_exp_le hb').mpr (hb (Set.mem_image_of_mem _ hx))

theorem normalized_nonattainment (hs : HasStats n t m) :
    Real.exp (score n t m) < Real.exp L := Real.exp_lt_exp.mpr (nonattainment hs)


/-- Taking more copies makes the cost of one constrained centre arbitrarily small. -/
theorem repeated_bound {r : ℕ} (ht : 0 < t) (hr : 0 < r)
    (h : ∀ k : ℕ, ∃ j, r ^ k ≤ j ∧ HasStats ((k+1)*n) ((k+1)*t) j) :
    score n t r ≤ L := by
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  let c := Real.log ((2 * (n:ℝ) - t) / t) / 2
  have hf (k : ℕ) : (k:ℝ) * Real.log r ≤ (L + c) * ((k + 1) * (t:ℝ)) := by
    obtain ⟨j, hj, hs⟩ := h k
    have hk : 0 < (k:ℝ) + 1 := by positivity
    have hlog := Real.log_le_log (by positivity : 0 < (r:ℝ) ^ k)
      (show (r:ℝ)^k ≤ j by exact_mod_cast hj)
    rw [Real.log_pow] at hlog
    have hu := score_le hs
    unfold score at hu
    push_cast at hu
    rw [show (2 * (((k:ℝ) + 1) * n) - (k+1)*t) / ((k+1)*t) = (2 * n - t) / (t:ℝ)
      by field_simp] at hu
    exact hlog.trans ((div_le_iff₀ (by positivity : 0 < ((k:ℝ)+1)*t)).mp (sub_le_iff_le_add.mp hu))
  change Real.log r / t - c ≤ L
  rw [sub_le_iff_le_add, div_le_iff₀ ht']
  by_contra! hlt
  have hp := sub_pos.mpr hlt
  obtain ⟨k, hk⟩ := exists_nat_gt ((L + c) * t / (Real.log r - (L + c) * t))
  have hk' := (div_lt_iff₀ hp).mp hk
  linarith [hf k]

/-- A finite, computable lower bound on the optimal log-score, valid for
every free vertex off a tight packing. -/
theorem gain {P : Finset V} {b : V}
    (hg : G.IsAcyclic) (ht0 : 0 < t) (ht : MinSize G t) (hp : Pack G P)
    (hc : P.card = t) (hn : b ∉ P) (hb : b ∈ free G t)
    (hm : 1 < (sols G t).card) :
    score (Fintype.card V) t (sols G t).card < score (Fintype.card V) t (relaxed G t b).card ∧
    score (Fintype.card V) t (relaxed G t b).card ≤ L := by
  have hlt := relaxed_strict (single_hole hg ht hp hc hb hn)
  have h0 := (feasible ht).2
  refine ⟨?_, repeated_bound ht0 (h0.trans hlt) (fan hg ht0 hp hc hn hm)⟩
  unfold score
  gcongr

end Forest
