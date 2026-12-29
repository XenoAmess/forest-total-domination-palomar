module

public import Sharp.Defs

@[expose] public section

/-! A frequency-sensitive product bound on the number of minimum sets. -/
noncomputable section
open Finset
open scoped Classical
namespace Forest.Sharp

variable {V : Type} [Fintype V] {G : SimpleGraph V} {t : ℕ} {P : Finset V} {K : ℝ}

/-- Encode minimum sets by an array of choices. Off the family use arbitrary neighbours. -/
theorem choices (ht : MinSize G t) (hp : Pack G P) (hc : P.card = t) :
    ∃ f : Finset V → V → V, (∀ D x, G.Adj x (f D x)) ∧
      (∀ D ∈ sols G t, P.image (f D) = D) ∧
      (∀ D ∈ sols G t, ∀ x ∈ P, ∀ y ∈ D, G.Adj x y → f D x = y) := by
  have exists_choice (D : Finset V) (x : V) : ∃ y, G.Adj x y ∧ (D ∈ sols G t → y ∈ D) := by
    by_cases h : D ∈ sols G t
    · obtain ⟨y,hy,hxy⟩ := (mem_sols.mp h).1 x
      exact ⟨y,hxy,fun _ => hy⟩
    · obtain ⟨A,ha,_⟩ := ht.1
      obtain ⟨y,_,hxy⟩ := ha x
      exact ⟨y,hxy,fun e => (h e).elim⟩
  choose f hf using exists_choice
  have full (D) (hD : D ∈ sols G t) : P.image (f D) = D := by
    have hi : Set.InjOn (f D) ↑P := by
      intro x hx z hz he
      exact hp hx hz (he ▸ (hf D x).1) (hf D z).1
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x, _, rfl⟩ := mem_image.mp hy
      exact (hf D x).2 hD
    · rw [card_image_of_injOn hi, hc, (mem_sols.mp hD).2]
  refine ⟨f,fun D x => (hf D x).1,full,?_⟩
  intro D hD x hx y hy hxy
  rw [← full D hD] at hy
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  rw [hp hx hz hxy (hf D z).1]

theorem together (hk : 2 ≤ K) {y z : V} (hy : y ∈ popular G t K)
    (hz : z ∈ popular G t K) : ∃ D ∈ sols G t, y ∈ D ∧ z ∈ D := by
  by_contra! h
  have sub : sols G t ⊆ ((sols G t).filter fun D => y ∉ D) ∪
      ((sols G t).filter fun D => z ∉ D) := by
    intro D hd
    by_cases h1 : y ∈ D
    · exact mem_union_right _ (mem_filter.mpr ⟨hd,h D hd h1⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hd,h1⟩)
  have hsum : (sols G t).card ≤ misses G t y + misses G t z :=
    (card_le_card sub).trans (card_union_le _ _)
  have hsum' : ((sols G t).card:ℝ) ≤ (misses G t y:ℝ) + misses G t z := by
    exact_mod_cast hsum
  have hk' : 2 ≤ K^2 := by nlinarith
  linarith only [hsum', (mem_filter.mp hy).2, (mem_filter.mp hz).2,
    mul_le_mul_of_nonneg_right hk' (Nat.cast_nonneg (α := ℝ) (misses G t y)),
    mul_le_mul_of_nonneg_right hk' (Nat.cast_nonneg (α := ℝ) (misses G t z))]

/-- Each popular vertex occupies a different packing block. -/
theorem popular_card (ht : MinSize G t) (hp : Pack G P) (hc : P.card = t) (hk : 2 ≤ K) :
    (popular G t K).card + (uncovered G P (popular G t K)).card ≤ t := by
  obtain ⟨f,hf,full,unique⟩ := choices ht hp hc
  let C := popular G t K
  let R := uncovered G P C
  have ex (y : ↥C) : ∃ x : ↥(P \ R), G.Adj x.val y.val := by
    obtain ⟨D,hD,hy,_⟩ := together hk y.property y.property
    rw [← full D hD] at hy
    obtain ⟨x,hx,he⟩ := mem_image.mp hy
    have had : G.Adj x y.val := he ▸ hf D x
    have hnx : x ∉ R := fun hr => (mem_filter.mp hr).2 _ y.property had
    exact ⟨⟨x,mem_sdiff.mpr ⟨hx,hnx⟩⟩,had⟩
  choose b hb using ex
  have hi : Function.Injective b := by
    intro y z h
    obtain ⟨D,hD,hy,hz⟩ := together hk y.property z.property
    have hx := (mem_sdiff.mp (b y).property).1
    have hx' : G.Adj (b y).val z.val := by rw [h]; exact hb z
    exact Subtype.ext ((unique D hD _ hx _ hy (hb y)).symm.trans (unique D hD _ hx _ hz hx'))
  have hsize : C.card ≤ (P \ R).card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective b hi
  have hr : R ⊆ P := filter_subset _ _
  rw [card_sdiff_of_subset hr] at hsize
  change C.card + R.card ≤ t
  have := card_le_card hr
  omega

/-- The log-sum inequality applied to the product of positive coordinate weights. -/
theorem log_count {I A : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    {S : Finset A} (hn : 0 < S.card) (f : A → ∀ i, J i) (hi : Set.InjOn f ↑S)
    (w : ∀ i, J i → ℝ) (hw : ∀ i y, 0 < w i y) :
    S.card * Real.log S.card ≤
      ∑ i, ((S.card:ℝ) * Real.log (∑ y, w i y) - ∑ D ∈ S, Real.log (w i (f D i))) := by
  let W (x : ∀ i, J i) := ∏ i, w i (x i)
  let Z := ∏ i, ∑ y, w i y
  have hm : (0:ℝ) < S.card := by exact_mod_cast hn
  have hw' (x) : 0 < W x := prod_pos fun i _ => hw i _
  have hs (i : I) : 0 < ∑ y, w i y := by
    obtain ⟨D,_⟩ := card_pos.mp hn
    exact sum_pos (fun y _ => hw i y) ⟨f D i, mem_univ _⟩
  have hz : 0 < Z := prod_pos fun i _ => hs i
  have hsum : ∑ D ∈ S, W (f D) ≤ Z := by
    unfold Z
    rw [Fintype.prod_sum]
    exact sum_le_sum_of_injOn f hi (subset_univ _) (fun _ _ => le_rfl)
      (fun x _ _ => (hw' x).le)
  have h (D : A) : Real.log S.card + (∑ i, Real.log (w i (f D i))) - Real.log Z ≤
      S.card * W (f D) / Z - 1 := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos (mul_pos hm (hw' (f D))) hz)
    rw [Real.log_div (mul_pos hm (hw' _)).ne' hz.ne',Real.log_mul hm.ne' (hw' _).ne'] at hlog
    simpa only [W,Real.log_prod (fun i _ => (hw i _).ne')] using hlog
  have hg := sum_le_sum (s := S) (fun D _ => h D)
  rw [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, sum_const, nsmul_eq_mul,
      sum_sub_distrib, ← sum_div, ← mul_sum, sum_const, nsmul_eq_mul, mul_one, sum_comm] at hg
  have hlogZ : Real.log Z = ∑ i, Real.log (∑ y, w i y) :=
    Real.log_prod fun i _ => (hs i).ne'
  rw [sum_sub_distrib, ← mul_sum, ← hlogZ]
  have hub : (S.card:ℝ) * (∑ D ∈ S, W (f D)) / Z ≤ S.card :=
    (div_le_iff₀ hz).mpr (mul_le_mul_of_nonneg_left hsum hm.le)
  linarith only [hg,hub]


/-- Outside the favourite symbol pay a factor of K. Its log cost is at most
one unit of 1/K per word if the favourite is missed by fewer than M/K² words. -/
theorem favourite {A B : Type} [Fintype B] [DecidableEq B] {S : Finset A} {f : A → B}
    (hk : 2 ≤ K) (b : B)
    (hm : K^2 * (((S.filter fun D => f D ≠ b).card):ℝ) ≤ S.card) :
    ∃ w : B → ℝ, (∀ y, 0 < w y) ∧
      S.card * Real.log (∑ y, w y) - (∑ D ∈ S, Real.log (w (f D))) ≤
        S.card * ((Fintype.card B : ℝ)/K + 1/K) := by
  have hk0 : 0 < K := by linarith
  let w (y : B) : ℝ := if y = b then 1 else 1/K
  have hw (y : B) : 0 < w y := by unfold w; split <;> positivity
  refine ⟨w,hw,?_⟩
  have hsum : ∑ y, w y ≤ 1 + (Fintype.card B:ℝ)/K := by
    calc
      _ ≤ ∑ y : B, ((if y = b then (1:ℝ) else 0) + 1/K) := by
        refine sum_le_sum fun y _ => ?_
        by_cases hy : y = b
        · simp only [w,ite_eq_left hy]; exact le_add_of_nonneg_right (by positivity)
        · simp [w, hy]
      _ = _ := by rw [sum_add_distrib]; simp [div_eq_mul_inv]
  have hlog : Real.log (∑ y, w y) ≤ (Fintype.card B : ℝ)/K := by
    have hs : 0 < ∑ y, w y := sum_pos (fun y _ => hw y) ⟨b,mem_univ _⟩
    linarith only [hsum,Real.log_le_sub_one_of_pos hs]
  let a := (S.filter fun D => f D ≠ b).card
  have hcost : ∑ D ∈ S, Real.log (w (f D)) = -(a * Real.log K) := by
    have e (D : A) : Real.log (w (f D)) = if f D ≠ b then -Real.log K else 0 := by
      by_cases h : f D = b <;> simp [w,h,one_div]
    simp_rw [e]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_neg]
  have hbound : a * Real.log K ≤ S.card * (1/K) := by
    rw [← mul_div_assoc,mul_one,le_div_iff₀ hk0]
    calc
      _ ≤ (a:ℝ) * K * K := by
        have h : Real.log K ≤ K := by linarith [Real.log_le_sub_one_of_pos hk0]
        gcongr
      _ = K^2 * a := by ring
      _ ≤ _ := hm
  rw [hcost,mul_add]
  linarith only [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg S.card),hbound]

/-- Weight each packing block with a popular neighbour by singling out
one such neighbour. Ordinary counting suffices on the remaining blocks. -/
theorem weighted (ht : MinSize G t) (hp : Pack G P) (hc : P.card = t) (hk : 2 ≤ K) :
    Real.log ((sols G t).card : ℝ) ≤
      (∑ x ∈ uncovered G P (popular G t K), Real.log ((block G x).card : ℝ)) +
        (Fintype.card V : ℝ)/K + (t : ℝ)/K := by
  obtain ⟨f,hf,full,unique⟩ := choices ht hp hc
  let R := uncovered G P (popular G t K)
  let S := sols G t
  let d (x : V) : ℝ := (block G x).card
  let cost (x : V) : ℝ := (if x ∈ R then Real.log (d x) else 0) + d x / K + 1/K
  let enc (D : Finset V) (x : ↥P) : ↥(block G x.val) :=
    ⟨f D x.val,mem_block.mpr (hf D x.val)⟩
  have hi : Set.InjOn enc ↑S := by
    intro D hD E hE he
    rw [← full D hD,← full E hE]
    exact image_congr fun x hx => congrArg Subtype.val (congrFun he ⟨x,hx⟩)
  have hk0 : 0 < K := by linarith
  have row (x : ↥P) : ∃ w : ↥(block G x.val) → ℝ, (∀ y, 0 < w y) ∧
      S.card * Real.log (∑ y, w y) - (∑ D ∈ S, Real.log (w (enc D x))) ≤
        S.card * cost x.val := by
    by_cases hr : x.val ∈ R
    · refine ⟨fun _ => 1, fun _ => one_pos,?_⟩
      have h : (0:ℝ) ≤ d x.val := Nat.cast_nonneg _
      simp only [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one,
        Real.log_one, mul_zero, sub_zero, cost, ite_eq_left hr]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      change Real.log (d x.val) ≤ _
      exact (le_add_of_nonneg_right (by positivity : 0 ≤ d x.val / K)).trans
        (le_add_of_nonneg_right (by positivity))
    · have h : ¬ ∀ y ∈ popular G t K, ¬ G.Adj x.val y :=
        fun hall => hr (mem_filter.mpr ⟨x.property,hall⟩)
      push Not at h
      obtain ⟨y,hy,hxy⟩ := h
      let b : ↥(block G x.val) := ⟨y,mem_block.mpr hxy⟩
      have hsub : (S.filter fun D => enc D x ≠ b) ⊆ (S.filter fun D => y ∉ D) := by
        intro D hd
        obtain ⟨hD,hn⟩ := mem_filter.mp hd
        exact mem_filter.mpr ⟨hD,fun hmem =>
          hn (Subtype.ext (unique D hD _ x.property y hmem hxy))⟩
      have hm : K^2 * (((S.filter fun D => enc D x ≠ b).card):ℝ) ≤ S.card :=
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hsub))
          (sq_nonneg K)).trans (mem_filter.mp hy).2.le
      simpa only [cost, ite_eq_right hr, zero_add, d, Fintype.card_coe] using
        (favourite (f := fun D => enc D x) (S := S) hk b hm)
  choose w hw using row
  have hm : 0 < S.card := (feasible ht).2
  have bound := (log_count hm enc hi w (fun i => (hw i).1)).trans
    (sum_le_sum fun x _ => (hw x).2)
  rw [← mul_sum, sum_coe_sort P cost] at bound
  have hlog := le_of_mul_le_mul_left bound (show (0:ℝ) < S.card by exact_mod_cast hm)
  have hsum : ∑ x ∈ P, d x ≤ (Fintype.card V:ℝ) := by
    have hb := block_budget ht hp hc (A := P) (Subset.refl _)
    have h : ∑ x ∈ P, (block G x).card ≤ Fintype.card V := by omega
    unfold d
    exact_mod_cast h
  have he : P.filter (· ∈ R) = R := by
    ext x
    exact mem_filter.trans ⟨And.right,fun h => ⟨(mem_filter.mp h).1,h⟩⟩
  apply hlog.trans
  simp only [cost, sum_add_distrib, ← sum_filter, he, ← sum_div, sum_const,
    nsmul_eq_mul, hc, mul_one]
  exact add_le_add_left (add_le_add_right (div_le_div_of_nonneg_right hsum hk0.le) _) _

end Forest.Sharp
