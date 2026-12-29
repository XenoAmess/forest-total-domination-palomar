module

public import Sharp

@[expose] public section

/-! Explicit forms of the unnumbered estimates and the logarithmic ratio in v3. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Forest.Sharp

theorem tangent_display {V : Type} {R : Finset V} {d : V → ℕ}
    {n t : ℕ} {B : ℝ} (ht : 0 < t) (htn : t ≤ n)
    (hb : B = (2*(n:ℝ)-t)/t) (hu : B ≤ 2916)
    (hd : ∀ x ∈ R, 0 < d x) (hbudget : (∑ x ∈ R, d x) + t ≤ n + R.card) :
    0 ≤ Real.log B - 1 + 1/B ∧ Real.log B - 1 + 1/B ≤ 12 ∧
    (∑ x ∈ R, Real.log (d x)) ≤ t * Real.log B / 2 +
       ((R.card:ℝ) - t/2) * (Real.log B - 1 + 1/B) := by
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
  exact ⟨h0,h12,by linarith only [hb',hv]⟩

theorem many_exceptions {V : Type} [Fintype V] {G : SimpleGraph V} {t : ℕ} {P : Finset V}
    (hg : G.IsAcyclic) (ht : MinSize G t) (ht0 : 0 < t) (hp : Pack G P) (hc : P.card = t)
    (h : 1/54 ≤ score (Fintype.card V) t (sols G t).card) :
    let C := popular G t 1000000
    t + 500*C.card < 500*(uncovered G P C).card ∧
    t < 1000*(uncovered G univ C \ P).card ∧
    ∃ b ∉ P, (block G b).card ≤ 3000000 ∧ ∀ y ∈ C, ¬ G.Adj b y := by
  have hs : HasStats (Fintype.card V) t (sols G t).card := ⟨V,_,G,hg,rfl,ht0,ht,rfl⟩
  have hk : (2:ℝ) ≤ 1000000 := by norm_num
  have hn := (Sep.compact hs h).2
  have hw := weighted ht hp hc hk
  let C := popular G t 1000000
  have hm := many_uncovered ht hp hc (show uncovered G P C ⊆ P from filter_subset _ _) hs h hw
  have hc' : C.card + (uncovered G P C).card ≤ t := popular_card ht hp hc hk
  have hcore : core G t ⊆ C := by
    intro y hy
    have he : (sols G t).filter (fun D => y ∉ D) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro D hd hnot
      exact hnot ((mem_filter.mp hy).2 D hd)
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simpa [misses,he] using (feasible ht).2
  have he := exception_count hg ht hp hcore
  change t + 500*C.card < 500*(uncovered G P C).card ∧
    t < 1000*(uncovered G univ C \ P).card ∧
    ∃ b ∉ P, (block G b).card ≤ 3000000 ∧ ∀ y ∈ C, ¬ G.Adj b y
  refine ⟨by omega, by omega, ?_⟩
  exact small_exception (D := 3000000) hg ht hp hcore (by omega)

theorem fraction_of_relaxed {V : Type} [Fintype V] {G : SimpleGraph V} {t : ℕ} {P : Finset V}
    (hg : G.IsAcyclic) (ht : MinSize G t) (ht0 : 0 < t) (hp : Pack G P) (hc : P.card = t)
    (h : 1/54 ≤ score (Fintype.card V) t (sols G t).card) :
    ∃ b ∉ P, (block G b).card ≤ 3000000 ∧
      ((sols G t).card : ℝ) + gapConstant * (relaxed G t b).card ≤ (relaxed G t b).card := by
  obtain ⟨b,hb,hd,hu⟩ := (many_exceptions hg ht ht0 hp hc h).2.2
  refine ⟨b,hb,hd,?_⟩
  have he := omission_fraction hg ht hp hc hb (by norm_num : (2:ℝ) ≤ 1000000) hu
  have hw : gapConstant ≤ saving (block G b).card := saving_anti hd
  rw [saving_eq] at hw
  exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg _)) _) he

theorem exact_pointwise {n t m : ℕ} (hs : HasStats n t m) (high : 1/54 ≤ score n t m) :
    gapConstant / (t:ℝ) ≤ log (exp L / exp (score n t m)) := by
  rw [← exp_sub, log_exp]
  exact pointwise hs high

theorem rounding {N : ℕ} (hn : 33000 ≤ N) :
    let k := (N-12000)/4500
    4 ≤ k ∧ 1500*(3*k+8) ≤ N ∧ N < 4500*k+16500 ∧ 4500*k+16500 ≤ 9000*k := by
  dsimp
  omega

theorem any_best_sharp {N : ℕ} (hN : 33000 ≤ N) {V : Type} [Fintype V]
    {G : SimpleGraph V} {t : ℕ} (hg : G.IsTree) (hn : Fintype.card V ≤ N)
    (ht : 0 < t) (hmin : MinSize G t)
    (hmax : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) (u : ℕ), H.IsTree →
      Fintype.card W ≤ N → 0 < u → MinSize H u →
      exp (score (Fintype.card W) u (sols H u).card) ≤
        exp (score (Fintype.card V) t (sols G t).card)) :
    let S_N := exp (score (Fintype.card V) t (sols G t).card)
    0 < gapConstant ∧ gapConstant / (N:ℝ) ≤ log (exp L / S_N) ∧
      log (exp L / S_N) ≤ 90000 / (N:ℝ) := by
  obtain ⟨W,i,H,u,hh,hn',hu,hmin',_,htop⟩ :=
    Sep.best (N := N) (by omega) lower.1
  have hi := exp_le_exp.mp (hmax W H u hh hn' hu hmin')
  have hs : HasStats (Fintype.card V) t (sols G t).card :=
    ⟨V,_,G,hg.2,rfl,ht,hmin,rfl⟩
  dsimp only
  rw [← exp_sub, log_exp]
  exact ⟨gap_pos, rate_of_max hN hs hn (fun a b c habc h => (htop a b c habc h).trans hi)⟩

end Forest.Sharp
