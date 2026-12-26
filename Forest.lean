module

public import Forest.Finite
public import Forest.Escape
public import Forest.Lower

@[expose] public section

/-!
# Normalization and endpoints

The log-score is the logarithm of the parameter in Petr, Portier and
Versteegen. Real powers in the formula below are positive real roots.
-/
noncomputable section
open Real
open scoped Classical
namespace Forest
variable {n t m : ℕ}

theorem normalize (ht : 0 < t) (hn : t ≤ n) (hm : 0 < m) :
    Real.exp (score n t m) =
      (m : ℝ) ^ (1 / (t:ℝ)) / Real.sqrt ((2 * (n:ℝ) - t) / t) := by
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  have hn' : (t:ℝ) ≤ n := by exact_mod_cast hn
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hb : 0 < (2 * (n:ℝ) - t) / t := div_pos (by linarith) ht'
  rw [score, Real.exp_sub, Real.rpow_def_of_pos hm', Real.sqrt_eq_rpow,
      Real.rpow_def_of_pos hb, mul_one_div, mul_one_div]

theorem lower : Real.log ((101987:ℝ)/100000) < score 13 8 30 ∧ score 13 8 30 ≤ L := by
  have ha : ((101987:ℝ)/100000)^8 * ((2*(13:ℝ) - 8)/8)^4 < 30 := by norm_num
  have hb := Real.log_lt_log (by norm_num) ha
  rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at hb
  refine ⟨?_, repeated_bound (by decide) (by decide) lower_family⟩
  unfold score
  push_cast at hb ⊢
  linarith

theorem endpoints :
    (101987:ℝ) / 100000 < 30 ^ ((1:ℝ) / 8) * 2 / 3 ∧
    30 ^ ((1:ℝ) / 8) * 2 / 3 ≤ Real.exp L ∧ Real.exp L ≤ (9 / 5 : ℝ) ^ ((1:ℝ) / 4) := by
  have he : Real.exp (score 13 8 30) = 30 ^ ((1:ℝ) / 8) * 2 / 3 := by
    rw [normalize (by decide) (by decide) (by decide)]
    push_cast
    rw [show Real.sqrt ((2 * 13 - 8) / 8) = 3 / 2 by
      apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr; norm_num]
    ring
  rw [← he, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 9 / 5), mul_one_div]
  exact ⟨(Real.log_lt_iff_lt_exp (by norm_num)).mp lower.1,
    Real.exp_le_exp.mpr lower.2, Real.exp_le_exp.mpr L_bounds.2⟩

theorem relaxed_bound {V : Type} [Fintype V] {G : SimpleGraph V} {P : Finset V} {b : V}
    (hg : G.IsAcyclic) (ht0 : 0 < t) (hp : Pack G P) (hc : P.card = t)
    (hn : b ∉ P) (hm : 1 < (sols G t).card) :
    score (Fintype.card V) t (relaxed G t b).card ≤ L :=
  repeated_bound ht0 ((Nat.zero_lt_one.trans hm).trans_le
    (Finset.card_le_card (sols_subset_relaxed G t b))) (fan hg ht0 hp hc hn hm)


def relaxedValues : Set ℝ := {z |
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (P : Finset V) (b : V) (t : ℕ),
    G.IsAcyclic ∧ 0 < t ∧ MinSize G t ∧ Pack G P ∧ P.card = t ∧ b ∉ P ∧
    1 < (sols G t).card ∧ score (Fintype.card V) t (relaxed G t b).card = z}

theorem improves_to_relaxed (hs : HasStats n t m) (hz : 0 < score n t m) :
    ∃ z ∈ relaxedValues, score n t m < z := by
  obtain ⟨V,i,G,hg,rfl,ht0,ht,rfl⟩ := hs
  obtain ⟨P,hp,hc⟩ := exists_pack hg ht
  obtain ⟨b,hb,hn⟩ := outside hg ht hp hc (lt_of_not_ge fun hle =>
    hz.not_ge (few_free ht ht0 hp hc hle))
  have hm := multiple ht0 (feasible ht).1 (feasible ht).2 hz
  exact ⟨_, ⟨V,i,G,P,b,t,hg,ht0,ht,hp,hc,hn,hm,rfl⟩, (gain hg ht0 ht hp hc hn hb hm).1⟩

theorem relaxed_lub : IsLUB relaxedValues L := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨V,i,G,P,b,t,hg,ht0,_,hp,hc,hn,hm,rfl⟩
    exact relaxed_bound hg ht0 hp hc hn hm
  · intro u hu
    obtain ⟨j,hj,hpos⟩ := positive_example
    obtain ⟨z,hz,hlt⟩ := improves_to_relaxed hj hpos
    apply csSup_le (show values.Nonempty from ⟨_,19,12,j,hj,rfl⟩)
    rintro _ ⟨n,t,m,hs,rfl⟩
    rcases le_or_gt (score n t m) 0 with h|h
    · exact h.trans ((hpos.trans hlt).le.trans (hu hz))
    obtain ⟨w,hw,hw'⟩ := improves_to_relaxed hs h
    exact hw'.le.trans (hu hw)

theorem order_ratio (hs : HasStats n t m) {c : ℝ} (hc : 0 < c) (h : c ≤ score n t m) :
    ((2 * (n:ℝ) - t) / t) ≤ 1 / c^2 := by
  have ht : 0 < (t:ℝ) := by exact_mod_cast hs.facts.1
  have hn : (t:ℝ) ≤ n := by exact_mod_cast hs.facts.2.1
  have hp : 0 < (2 * (n:ℝ) - t) / t := div_pos (by linarith) ht
  have ha := (le_div_iff₀ (Real.sqrt_pos.mpr hp)).mp (h.trans (density hs).1)
  have hb := pow_le_pow_left₀ (by positivity) ha 2
  rw [mul_pow, Real.sq_sqrt hp.le, one_pow, mul_comm] at hb
  exact (le_div_iff₀ (by positivity)).mpr hb


/-- The explicit single-edge construction, with the same total size as a
disjoint union of two copies and at least one extra minimum set. -/
theorem single_edge {V : Type} [Fintype V] {G : SimpleGraph V}
    (hg : G.IsAcyclic) (ht : MinSize G t) (ht0 : 0 < t)
    (hs : 0 < score (Fintype.card V) t (sols G t).card) :
    ∃ a b : V, ∃ H : SimpleGraph (V ⊕ V), H = Glue.joined G G a b ∧
      H.IsAcyclic ∧ (G.Connected → H.Connected) ∧ MinSize H (2*t) ∧
      (sols G t).card ^ 2 < (sols H (2*t)).card ∧
      score (Fintype.card V) t (sols G t).card <
        score (Fintype.card (V ⊕ V)) (2*t) (sols H (2*t)).card := by
  obtain ⟨P,hp,hc⟩ := exists_pack hg ht
  obtain ⟨b,hb,hn⟩ := outside hg ht hp hc (lt_of_not_ge fun hle =>
    hs.not_ge (few_free ht ht0 hp hc hle))
  have hm := multiple ht0 (feasible ht).1 (feasible ht).2 hs
  obtain ⟨a,_,H,he,ha,hcon,hmin,hlt⟩ :=
    bridge_witness hg hp hc hn (single_hole hg ht hp hc hb hn) hm
  refine ⟨a,b,H,he,ha,hcon,hmin,hlt,?_⟩
  rw [Fintype.card_sum, ← two_mul]
  exact doubling ht0 (feasible ht).2 hlt

theorem log_gap {V : Type} [Fintype V] {G : SimpleGraph V} {P : Finset V}
    (hg : G.IsAcyclic) (ht : MinSize G t) (ht0 : 0 < t)
    (hp : Pack G P) (hc : P.card = t) (hm : (sols G t).card = m)
    (hs : 0 < score (Fintype.card V) t m) :
    ∃ b ∉ P, let R : ℝ := (relaxed G t b).card
             Real.log (R / m) / t ≤ L - score (Fintype.card V) t m ∧
             Real.log (1 + 1 / (m:ℝ)) / t ≤ Real.log (R / m) / t ∧
             0 < Real.log (1 + 1 / (m:ℝ)) / t := by
  subst m
  obtain ⟨b,hb,hn⟩ := outside hg ht hp hc (lt_of_not_ge fun hle =>
    hs.not_ge (few_free ht ht0 hp hc hle))
  refine ⟨b,hn,?_⟩
  have hm := multiple ht0 (feasible ht).1 (feasible ht).2 hs
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht0
  have hu := relaxed_bound hg ht0 hp hc hn hm
  have hpM : 0 < ((sols G t).card:ℝ) := by exact_mod_cast (feasible ht).2
  have hR := relaxed_strict (single_hole hg ht hp hc hb hn)
  have hr : ((sols G t).card:ℝ) + 1 ≤ (relaxed G t b).card := by exact_mod_cast hR
  have hpR : 0 < ((relaxed G t b).card:ℝ) := by linarith
  dsimp only
  refine ⟨?_, ?_, div_pos (Real.log_pos (by simpa using one_div_pos.mpr hpM)) ht'⟩
  · rw [Real.log_div hpR.ne' hpM.ne', sub_div]
    unfold score at *
    linarith
  · apply div_le_div_of_nonneg_right _ ht'.le
    apply Real.log_le_log (by positivity)
    rw [le_div_iff₀ hpM, add_mul, one_mul, div_mul_cancel₀ _ hpM.ne']
    exact hr

open Filter Topology

theorem near_extremizers (N T M : ℕ → ℕ) (h : ∀ i, HasStats (N i) (T i) (M i))
    (hs : Tendsto (fun i => Real.exp (score (N i) (T i) (M i))) atTop (𝓝 (Real.exp L))) :
    Tendsto T atTop atTop ∧ ∃ C : ℝ, ∀ i, (N i : ℝ) / T i ≤ C := by
  have ev {c : ℝ} (hc : c < L) : ∀ᶠ i in atTop, c < score (N i) (T i) (M i) := by
    filter_upwards [hs.eventually (lt_mem_nhds (Real.exp_lt_exp.mpr hc))] with i hi
    exact Real.exp_lt_exp.mp hi
  constructor
  · refine tendsto_atTop.2 fun k => ?_
    obtain ⟨c,hc,hsep⟩ := escape k
    filter_upwards [ev hc] with i hi
    exact (hsep _ _ _ (h i) hi).le
  · have hc := half_pos L_bounds.1
    obtain ⟨k,hk⟩ := eventually_atTop.1 (ev (half_lt_self L_bounds.1))
    let f := fun i => (N i:ℝ) / T i
    have hf := (Set.finite_Iic k).image f
    obtain ⟨b,hb⟩ := hf.bddAbove
    refine ⟨max b ((1 / (L/2)^2 + 1) / 2), fun i => ?_⟩
    rcases le_total i k with hij | hij
    · exact le_max_of_le_left (hb ⟨i,hij,rfl⟩)
    · apply le_max_of_le_right
      have hB := order_ratio (h i) hc (hk i hij).le
      have ht : 0 < (T i:ℝ) := by exact_mod_cast (h i).facts.1
      rw [sub_div, div_self ht.ne', mul_div_assoc] at hB
      linarith


theorem HasStats.two_le (hs : HasStats n t m) : 2 ≤ t := by
  obtain ⟨V,i,G,_,_,ht,⟨⟨D,hd,rfl⟩,_⟩,_⟩ := hs
  obtain ⟨x,hx⟩ := Finset.card_pos.mp ht
  obtain ⟨y,hy,hxy⟩ := hd x
  exact Finset.one_lt_card.mpr ⟨x,hx,y,hy,hxy.ne⟩

theorem normalized_upper (hs : HasStats n t m) :
    (Real.exp (score n t m))^t ≤ (9/5:ℝ) ^ (((t:ℝ)-2)/4) := by
  have h := upper hs
  rw [Nat.cast_sub hs.two_le] at h
  push_cast at h
  rw [← Real.exp_natCast_mul, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 9/5)]
  apply Real.exp_le_exp.mpr
  linarith

theorem normalized_relaxed_supremum :
    IsLUB (Real.exp '' relaxedValues) (Real.exp L) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact Real.exp_le_exp.mpr (relaxed_lub.1 hz)
  · intro b hb
    obtain ⟨j,hj,hpos⟩ := positive_example
    obtain ⟨z,hz,_⟩ := improves_to_relaxed hj hpos
    have hb' : 0 < b := (Real.exp_pos _).trans_le (hb (Set.mem_image_of_mem _ hz))
    apply (Real.le_log_iff_exp_le hb').mp
    exact relaxed_lub.2 fun x hx =>
      (Real.le_log_iff_exp_le hb').mpr (hb (Set.mem_image_of_mem _ hx))

/-- A finite maximizer has a positive computable gap in one direction
and a universal reciprocal error estimate in the other. -/
theorem finite_window {k : ℕ} (hk : 0 < k) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (u : ℕ),
      G.IsTree ∧ Fintype.card V ≤ 1500*(3*k+8) ∧ 0 < u ∧ MinSize G u ∧
      ∀ R : ℝ, R = score (Fintype.card V) u (sols G u).card →
      (∀ n t m, HasStats n t m → n ≤ 1500*(3*k+8) → score n t m ≤ R) ∧
      0 < Real.log (1 + 1 / ((sols G u).card:ℝ)) / u ∧
      Real.log (1 + 1 / ((sols G u).card:ℝ)) / u ≤ L - R ∧ L - R ≤ 10/k := by
  obtain ⟨V,iV,G,u,hg,hn,hu,ht,hlo,hmax⟩ :=
    Sep.best (N := 1500*(3*k+8)) (by omega) lower.1
  refine ⟨V,iV,G,u,hg,hn,hu,ht,?_⟩
  rintro R rfl
  obtain ⟨P,hp,hc⟩ := exists_pack hg.2 ht
  obtain ⟨b,_,hgap,hgap',hpos⟩ := log_gap hg.2 ht hu hp hc rfl (by linarith)
  have hcap := cap (show HasStats (Fintype.card V) u (sols G u).card from
    ⟨V,iV,G,hg.2,rfl,hu,ht,rfl⟩)
  have htop := Sep.finite_upper hk hlo hcap hmax
  exact ⟨hmax,hpos,hgap'.trans hgap,by linarith⟩

end Forest
