module

public import Forest

/-! Explicit consequences used in the v1 text. The score equals log λ. -/
@[expose] public section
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

end Forest
