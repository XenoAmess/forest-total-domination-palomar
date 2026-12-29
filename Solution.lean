module

public import Exact
public import WeightDisplays
public import EveryOrder

@[expose] public section

/-! Consequences from the first two versions, now checked with the sharp bound. -/
noncomputable section
namespace Forest
open Finset Real
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {P D : Finset V} {t : ℕ}

theorem tight_blocks (hp : Pack G P) (hc : P.card = t) (hd : D ∈ sols G t) :
    (∀ p ∈ P, ∃! y, y ∈ D ∧ G.Adj p y) ∧
    (∀ y ∈ D, ∃ p ∈ P, G.Adj p y) := by
  obtain ⟨hdom,hsize⟩ := mem_sols.mp hd
  choose f hf ha using hdom
  have full : P.image f = D := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x,_,rfl⟩ := mem_image.mp hy
      exact hf x
    · have hi : Set.InjOn f P := by
        intro x hx y hy e
        exact hp hx hy (ha x) (e.symm ▸ ha y)
      rw [card_image_of_injOn hi,hc,hsize]
  constructor
  · intro x hx
    refine ⟨f x, ⟨hf x, ha x⟩, ?_⟩
    rintro y ⟨hy,he⟩
    rw [← full] at hy
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hy
    exact congrArg f (hp hp' hx (ha p) he)
  · intro y hy
    rw [← full] at hy
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hy
    exact ⟨p,hp',ha p⟩

omit [Fintype V] in
theorem relaxed_minimum (hp : Pack G P) (hc : P.card = t) {b : V} (hb : b ∉ P)
    (hd : ∀ x, x ≠ b → ∃ y ∈ D, G.Adj x y) : t ≤ D.card := by
  have h : ∀ x ∈ P, ∃ y ∈ D, G.Adj x y := fun x hx => hd x (by rintro rfl; contradiction)
  choose f hf ha using h
  rw [← hc, ← card_attach]
  exact card_le_card_of_injOn (fun x : ↥P => f x x.property) (by
    intro x hx
    exact hf x x.property) (by
    intro x hx y hy e
    apply Subtype.ext
    change f x x.property = f y y.property at e
    exact hp x.property y.property (ha x x.property) (e.symm ▸ ha y y.property))

theorem any_best_tree {k : ℕ} (hk : 0 < k) (hg : G.IsTree)
    (hn : Fintype.card V ≤ 1500*(3*k+8)) (ht : 0 < t) (hmin : MinSize G t)
    (hmax : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) (u : ℕ), H.IsTree →
      Fintype.card W ≤ 1500*(3*k+8) → 0 < u → MinSize H u →
      exp (score (Fintype.card W) u (sols H u).card) ≤
        exp (score (Fintype.card V) t (sols G t).card)) :
    0 < log (1 + 1 / ((sols G t).card:ℝ)) / t ∧
    log (1 + 1 / ((sols G t).card:ℝ)) / t ≤
      log (exp L / exp (score (Fintype.card V) t (sols G t).card)) ∧
    log (exp L / exp (score (Fintype.card V) t (sols G t).card)) ≤ 10/k := by
  rw [← exp_sub, log_exp]
  obtain ⟨W, i, H, u, hh, hn', hu, hmin', hlo, htop⟩ :=
    Sep.best (N := 1500*(3*k+8)) (by omega) lower.1
  have hself := htop _ _ _ ⟨V, inferInstance, G, hg.2, rfl, ht, hmin, rfl⟩ hn
  have hi := exp_le_exp.mp (hmax W H u hh hn' hu hmin')
  obtain ⟨P,hp,hc⟩ := exists_pack hg.2 hmin
  obtain ⟨_,_,ha,hb,hc'⟩ := log_gap hg.2 hmin ht hp hc rfl (by linarith)
  have hs := cap (show HasStats (Fintype.card W) u (sols H u).card from
    ⟨W,i,H,hh.2,rfl,hu,hmin',rfl⟩)
  have h := Sep.finite_upper hk hlo hs htop
  exact ⟨hc',hb.trans ha,by linarith [le_antisymm hi hself]⟩

theorem epsilon_tree {ε : ℝ} (he : 0 < ε) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (u : ℕ),
      H.IsTree ∧ 0 < u ∧ MinSize H u ∧
      (Fintype.card W:ℝ) ≤ 45000/ε + 16500 ∧
      0 < log (exp L / exp (score (Fintype.card W) u (sols H u).card)) ∧
      log (exp L / exp (score (Fintype.card W) u (sols H u).card)) < ε := by
  let k : ℕ := ⌊10 / ε⌋₊ + 1
  have hk : 0 < k := Nat.succ_pos _
  have hi : (10:ℝ)/ε < k := by simpa [k] using Nat.lt_floor_add_one (10/ε)
  have hlo : (k:ℝ) ≤ 10/ε + 1 := by
    simpa [k] using Nat.floor_le (show 0 ≤ (10:ℝ)/ε by positivity)
  obtain ⟨W,i,H,u,hh,hn,hu,hm,h⟩ := finite_window hk
  obtain ⟨_,hp,hb,hc⟩ := h _ rfl
  refine ⟨W,i,H,u,hh,hu,hm,?_,?_⟩
  · have hn' : (Fintype.card W:ℝ) ≤ 1500*(3*(k:ℝ)+8) := by exact_mod_cast hn
    rw [show (45000:ℝ)/ε = 4500*(10/ε) by ring]
    linarith
  · rw [← exp_sub,log_exp]
    exact ⟨hp.trans_le hb,hc.trans_lt ((div_lt_iff₀ (by positivity : (0:ℝ)<k)).mpr
      (by rw [mul_comm]; exact (div_lt_iff₀ he).mp hi))⟩

theorem exact_degree_budget [DecidableRel G.Adj] (hg : G.IsAcyclic) (ht : MinSize G t)
    (hp : Pack G P) (hc' : P.card = t) :
    let R := P ∩ free G t
    let A := R ∩ core G t
    let Q := R \ A
    2*A.card + Q.card + (t - R.card - A.card) = t ∧
      (∑ x ∈ Q, (G.degree x - 1)) ≤ t - 2 := by
  let R := P ∩ free G t
  let A := R ∩ core G t
  let Q := R \ A
  have ha : A ⊆ R := inter_subset_left
  have hc : A.card ≤ (core G t).card := card_le_card inter_subset_right
  have hs : (core G t).card + R.card ≤ t := core_add_free_le ht hp
  change 2*A.card + Q.card + (t - R.card - A.card) = t ∧ _
  refine ⟨?_, ?_⟩
  · have hq : Q.card + A.card = R.card := card_sdiff_add_card_eq_card ha
    omega
  change (∑ x ∈ Q, (G.degree x - 1)) ≤ t - 2
  rcases Q.eq_empty_or_nonempty with h | hne
  · simp [h]
  have hq (x : V) (hx : x ∈ Q) : x ∉ core G t ∧ 2 ≤ G.degree x := by
    obtain ⟨hxr, hxa⟩ := mem_sdiff.mp hx
    refine ⟨fun h => hxa (mem_inter.mpr ⟨hxr, h⟩), ?_⟩
    obtain ⟨y, z, hxy, hxz, hyz⟩ := free_two_neighbours ht (mem_inter.mp hxr).2
    rw [← G.card_neighborFinset_eq_degree]
    exact one_lt_card.mpr ⟨y, (G.mem_neighborFinset _ _).mpr hxy,
      z, (G.mem_neighborFinset _ _).mpr hxz, hyz⟩
  have he := excess hg Q hne hq
  have hsize : Q.card ≤ R.card := card_le_card sdiff_subset
  have heq : (∑ x ∈ Q, (G.degree x - 1)) = (∑ x ∈ Q, (G.degree x - 2)) + Q.card := by
    rw [card_eq_sum_ones, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have := (hq x hx).2
    omega
  omega

theorem loss_product {V : Type} {A R : Finset V} {d : V → ℕ} {n t m : ℕ}
    (ht : 0 < t) (htn : t ≤ n) (hd : ∀ x ∈ R, 0 < d x) (ha : A ⊆ R)
    (hsize : A.card + R.card ≤ t)
    (hsum : (∑ x ∈ R, d x) + (t - R.card) ≤ n)
    (hm : Real.log m ≤ ∑ x ∈ R, Real.log (d x)) :
    (exp (score n t m))^(2*t) ≤ ∏ x ∈ R \ A, (d x : ℝ)^2 / (2 * (d x : ℝ) - 1) := by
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
  have hf (x : V) (hx : x ∈ R \ A) : (1:ℝ) ≤ d x := by exact_mod_cast hd x (hq hx)
  have hf' (x : V) (hx : x ∈ R \ A) : 0 < (d x:ℝ)^2 / (2*(d x:ℝ)-1) := by
    have := hf x hx
    exact div_pos (pow_pos (by linarith) _) (by linarith)
  rw [← exp_natCast_mul, ← Real.le_log_iff_exp_le (prod_pos hf'), Real.log_prod (fun x hx => (hf' x hx).ne')]
  have he : ∀ x ∈ R \ A, Real.log ((d x:ℝ)^2 / (2*(d x:ℝ)-1)) =
      2 * Real.log (d x) - Real.log (2*(d x:ℝ)-1) := by
    intro x hx
    have := hf x hx
    rw [Real.log_div (pow_ne_zero _ (by linarith)) (by linarith),Real.log_pow]
    norm_num
  rw [sum_congr rfl he,sum_sub_distrib,← mul_sum]
  push_cast
  change 2 * (t : ℝ) * (Real.log m / t - Real.log B / 2) ≤ _
  rw [mul_assoc, mul_sub, mul_div_cancel₀ _ ht'.ne']
  linarith only [hmean, hm]

theorem pointwise_loss {d : ℕ} (hd : 0 < d) :
    ((d:ℝ)^2 / (2*(d:ℝ)-1))^2 ≤ (9/5:ℝ)^(d-1) := by
  have h : (1:ℝ) ≤ d := by exact_mod_cast hd
  have q : 0 < 2*(d:ℝ)-1 := by linarith
  have h' : 0 < (d:ℝ) := by linarith
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow, Real.log_pow,
      Real.log_div (by positivity) q.ne', Real.log_pow,Nat.cast_sub hd]
  push_cast
  linarith [log_degree_bound hd]


/-- The domain restriction in Section 1, in the graph's own vertex type. -/
theorem positive_minimum_iff :
    (∃ u, 0 < u ∧ MinSize G u) ↔ Nonempty V ∧ ∀ x, ∃ y, G.Adj x y := by
  constructor
  · rintro ⟨u,hu,⟨D,hd,hc⟩,_⟩
    obtain ⟨x,_⟩ := card_pos.mp (show 0 < D.card by omega)
    refine ⟨⟨x⟩,fun v => ?_⟩
    obtain ⟨w,_,hv⟩ := hd v
    exact ⟨w,hv⟩
  · rintro ⟨⟨v⟩,h⟩
    let F : Finset (Finset V) := univ.filter (Dom G)
    have hf : F.Nonempty := by
      refine ⟨univ,mem_filter.mpr ⟨mem_univ _,fun x => ?_⟩⟩
      obtain ⟨y,hy⟩ := h x
      exact ⟨y,mem_univ _,hy⟩
    obtain ⟨D,hd,hmin⟩ := F.exists_min_image Finset.card hf
    have hdom := (mem_filter.mp hd).2
    obtain ⟨w,hw,_⟩ := hdom v
    exact ⟨D.card,card_pos.mpr ⟨w,hw⟩,⟨D,hdom,rfl⟩,fun E he =>
      hmin E (mem_filter.mpr ⟨mem_univ _,he⟩)⟩

theorem component_average {n₁ n₂ t₁ t₂ : ℝ} (h : 0 < t₁) (h' : 0 < t₂) :
    (2*(n₁+n₂)-(t₁+t₂))/(t₁+t₂) =
      (t₁*((2*n₁-t₁)/t₁) + t₂*((2*n₂-t₂)/t₂))/(t₁+t₂) := by
  field_simp
  ring

theorem few_free_power (ht : MinSize G t) (ht0 : 0 < t) (hp : Pack G P)
    (hc : P.card = t) (h : 2 * (P ∩ free G t).card ≤ t) :
    ((sols G t).card : ℝ)^2 ≤ ((2 * (Fintype.card V : ℝ) - t) / t)^t := by
  have h0 : (0:ℝ) < t := by exact_mod_cast ht0
  have h1 : (t:ℝ) ≤ Fintype.card V := by exact_mod_cast (feasible ht).1
  have h2 : (0:ℝ) < (sols G t).card := by exact_mod_cast (feasible ht).2
  have hb : 0 < (2 * (Fintype.card V : ℝ) - t) / t := div_pos (by linarith) h0
  have he := few_free ht ht0 hp hc h
  unfold score at he
  have hi := (div_le_iff₀ h0).mp (sub_nonpos.mp he)
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow]
  push_cast
  linarith

theorem degree_step_ratio {u : ℝ} (h : 3 ≤ u) :
    4*u^2*(2*u+1) - 3*(u+1)^2*(2*u-1) = (2*u-5)*u^2+3 ∧
    ((u+1)^2/(2*(u+1)-1)) / (u^2/(2*u-1)) ≤ 4/3 := by
  refine ⟨by ring,?_⟩
  have h0 : 0 < u := by linarith
  have h1 : 0 < 2*u-1 := by linarith
  have h2 : 0 < 2*(u+1)-1 := by linarith
  rw [div_le_iff₀ (div_pos (pow_pos h0 2) h1), ← mul_div_assoc, div_le_div_iff₀ h2 h1]
  linarith [mul_nonneg (show 0 ≤ 2*u-5 by linarith) (sq_nonneg u)]

omit [Fintype V] in
theorem positive_summand {A R : Finset V} {d : V → ℕ} {n m : ℕ}
    (ht : 0 < t) (htn : t ≤ n) (hd : ∀ x ∈ R, 0 < d x) (ha : A ⊆ R)
    (hsize : A.card + R.card ≤ t) (hbudget : ∑ x ∈ R \ A, (d x - 1) ≤ t - 2)
    (hsum : (∑ x ∈ R, d x) + (t - R.card) ≤ n)
    (hm : log m ≤ ∑ x ∈ R, log (d x)) (hpos : 0 < score n t m) :
    let B := (2 * (n:ℝ) - t) / t
    ∃ x ∈ R \ A, 0 < 2*(d x:ℝ)/sqrt B - 1 - 1/B ∧
      sqrt B < 2*(d x:ℝ) ∧ 2*(d x:ℝ) ≤ 2*(t:ℝ) := by
  let B := (2 * (n:ℝ) - t) / t
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  have htn' : (t:ℝ) ≤ n := by exact_mod_cast htn
  have hb : 0 < B := div_pos (by linarith) ht'
  have hs := lt_of_lt_of_le (mul_pos (by positivity) hpos)
    (density_sum_refined ht htn hd ha hsize hsum hm)
  obtain ⟨x,hx,hh⟩ : ∃ x ∈ R \ A, 0 < 2*(d x:ℝ)/sqrt B - 1 - 1/B := by
    by_contra! h
    exact hs.not_ge (sum_nonpos h)
  have hdx := le_trans (single_le_sum (f := fun y => d y - 1) (fun _ _ => Nat.zero_le _) hx) hbudget
  have hh' := (lt_div_iff₀ (Real.sqrt_pos.mpr hb)).mp
    (show 1 < 2*(d x:ℝ)/sqrt B by linarith [one_div_pos.mpr hb])
  have hx' : (d x : ℝ) ≤ t := by exact_mod_cast (show d x ≤ t by omega)
  refine ⟨x,hx,hh,?_,by linarith⟩
  simpa [B] using hh'

namespace FourLeg

theorem figure_blocks :
    tree.neighborFinset 1 = {0,2} ∧ tree.neighborFinset 2 = {1,3} ∧
    tree.neighborFinset 5 = {4,6} ∧ tree.neighborFinset 6 = {5} ∧
    tree.neighborFinset 8 = {7,9} ∧ tree.neighborFinset 9 = {8} ∧
    tree.neighborFinset 11 = {10,12} ∧ tree.neighborFinset 12 = {11} := by
  decide +kernel

theorem central_set :
    ({1,2,4,5,7,8,10,11} : Finset Vertex) ∈ rooted tree 8 4 ∧
    (4 : Vertex) ∉ packing ∧ (3 : Vertex) ∉ packing := by
  rw [mem_rooted,mem_sols]
  unfold Dom
  decide +kernel

end FourLeg
namespace Sep

theorem seed_strict :
    log 30 < 5 ∧
    (1:ℝ)/54 < 1 - 100000/101987 - 5/8008 ∧
    1 - 100000/101987 - 5/8008 < score 13 8 30 - log 30 / 8008 ∧
    ∃ m, HasStats 13013 8008 m ∧ score 13 8 30 - log 30 / 8008 ≤ score 13013 8008 m := by
  have hu := log_lt_log (by norm_num : (0:ℝ) < 30) (by norm_num : (30:ℝ) < 2^5)
  rw [Real.log_pow] at hu
  push_cast at hu
  have hu' : log 30 < 5 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have he := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 100000/101987)
  rw [show (100000:ℝ)/101987 = (101987/100000:ℝ)⁻¹ by norm_num, Real.log_inv] at he
  obtain ⟨m,hm,hs⟩ := lower_family 1000
  refine ⟨hu',by norm_num,by linarith [lower.1],m,hs,?_⟩
  have hl := log_power hm
  unfold score
  norm_num at hl ⊢
  linarith

set_option maxRecDepth 4000 in
theorem cost_constants :
    (4:ℝ)^2*(9/5)*2916^2 < (53/20)^20 ∧ (53:ℝ)/20 < (21/20)^20 ∧
    log (4*2916*sqrt (9/5)) < 200*log (21/20) ∧ 200*log (21/20) ≤ 10 := by
  have h : (4:ℝ)^2*(9/5)*2916^2 < (53/20)^20 := by norm_num
  have h' : (53:ℝ)/20 < (21/20)^20 := by norm_num
  have he : (4*2916*sqrt (9/5:ℝ))^2 < (21/20)^400 := by
    rw [mul_pow,Real.sq_sqrt (by norm_num),mul_pow,show 400 = 20*20 by decide,pow_mul]
    rw [mul_right_comm]
    exact h.trans (pow_lt_pow_left₀ h' (by norm_num) (by decide))
  have hu := Real.log_lt_log (by positivity) he
  rw [Real.log_pow,Real.log_pow] at hu
  push_cast at hu
  exact ⟨h,h',by linarith,by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<21/20)]⟩

theorem strict_cost {r z : ℝ} (hl : 1 ≤ r) (hu : r ≤ 2916) (hz : z ≤ Real.log (9/5)/4) :
    log 4 + 2*z + log r - 1 + 3/r < 10 ∧
    (3 ≤ r → log 4 + 2*z + log r - 1 + 3/r ≤ log (4*2916*sqrt (9/5))) := by
  have hlarge (hr : 3 ≤ r) :
      log 4 + 2*z + log r - 1 + 3/r ≤ log (4*2916*sqrt (9/5)) := by
    have hd : 3/r ≤ 1 := (div_le_iff₀ (by linarith : 0 < r)).mpr (by linarith)
    rw [log_mul (by norm_num) (by positivity),log_mul (by norm_num) (by norm_num),log_sqrt (by norm_num)]
    linarith [Real.log_le_log (show 0 < r by linarith) hu]
  refine ⟨?_,hlarge⟩
  rcases le_total r 3 with hr | hr
  · have hd : 3/r ≤ 3 := (div_le_iff₀ (by linarith : 0 < r)).mpr (by linarith)
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4),
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 9/5),
      Real.log_le_sub_one_of_pos (show 0 < r by linarith)]
  · exact (hlarge hr).trans_lt (cost_constants.2.2.1.trans_le cost_constants.2.2.2)

end Sep

namespace DoubleHub

/-- The 19-vertex witness from the proof of Theorem 1.1 is connected. -/
theorem connected : tree.Connected := by
  have hroot (x : Vertex) : tree.Reachable x 0 := by
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      by_cases hx : x = 0
      · subst x
        exact .refl _
      have hl : parent x < x :=
        (by decide +kernel : ∀ y : Vertex, y ≠ 0 → parent y < y) x hx
      have hadj : tree.Adj x (parent x) := Or.inl ⟨hl, rfl⟩
      exact hadj.reachable.trans (ih _ hl)
  exact (SimpleGraph.connected_iff tree).mpr ⟨fun x y => (hroot x).trans (hroot y).symm, inferInstance⟩

end DoubleHub
end Forest
