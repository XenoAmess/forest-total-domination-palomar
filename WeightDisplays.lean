module

public import Sharp
public import Mathlib.Analysis.Convex.Jensen

@[expose] public section

/-! The two displays in the counting step of Proposition 7.1. -/
noncomputable section
open Finset
open scoped Classical
namespace Forest.Sharp

variable {I A : Type} {J : I → Type} {P R : Finset I} {S : Finset A} {K : ℝ}

/-- Coordinates in R are unrestricted. The dummy symbol b i there is ignored. -/
def symbolWeight (R : Finset I) (b : ∀ i, J i) (K : ℝ) (i : I) (y : J i) : ℝ :=
  if i ∈ R ∨ y = b i then 1 else 1 / K

def wordWeight (P R : Finset I) (b : ∀ i, J i) (K : ℝ) (u : ∀ i, J i) : ℝ :=
  ∏ i ∈ P, symbolWeight R b K i (u i)

theorem symbolWeight_pos (hk : 0 < K) (R : Finset I) (b : ∀ i, J i) (i : I) (y : J i) :
    0 < symbolWeight R b K i y := by
  unfold symbolWeight
  split <;> positivity

/-- Exact contribution of every word, feasible or not. -/
theorem wordWeight_partition [∀ i, Fintype (J i)] (hr : R ⊆ P) (b : ∀ i, J i) (K : ℝ) :
    (∑ u : (∀ i : ↥P, J i.val), ∏ i : ↥P, symbolWeight R b K i.val (u i)) =
      (∏ i ∈ R, (Fintype.card (J i) : ℝ)) *
        ∏ i ∈ P \ R, (1 + ((Fintype.card (J i) : ℝ) - 1) / K) := by
  let z (i : I) := ∑ y, symbolWeight R b K i y
  have hall := Fintype.prod_sum (fun (i : ↥P) (y : J i.val) => symbolWeight R b K i.val y)
  rw [← hall, prod_coe_sort P z, ← prod_sdiff hr, mul_comm]
  congr 1
  · exact prod_congr rfl fun i hi => by simp [z, symbolWeight, hi]
  · refine prod_congr rfl fun i hi => ?_
    have h := (mem_sdiff.mp hi).2
    have row (y : J i) : symbolWeight R b K i y =
        (if y = b i then (1 - 1/K) else 0) + 1/K := by
      by_cases hy : y = b i <;> simp [symbolWeight, h, hy]
    unfold z
    simp_rw [row]
    rw [sum_add_distrib]
    simp only [sum_ite_eq', mem_univ, ite_true, sum_const, card_univ, nsmul_eq_mul]
    ring

/-- The first display. Only the coordinates in P are needed to recover D. -/
theorem wordWeight_sum [∀ i, Fintype (J i)] {n : ℕ} (hk : 0 < K)
    (hr : R ⊆ P) (b : ∀ i, J i) (f : A → ∀ i, J i)
    (hi : Set.InjOn (fun D (i : ↥P) => f D i.val) ↑S)
    (hn : ∑ i ∈ P, Fintype.card (J i) ≤ n) :
    let U := ∏ i ∈ R, (Fintype.card (J i) : ℝ)
    let Z := U * ∏ i ∈ P \ R, (1 + ((Fintype.card (J i) : ℝ) - 1) / K)
    (∑ D ∈ S, wordWeight P R b K (f D)) ≤ Z ∧ Z ≤ Real.exp (n / K) * U := by
  intro U Z
  constructor
  · unfold Z U
    rw [← wordWeight_partition hr b K]
    refine sum_le_sum_of_injOn _ hi (subset_univ _) (fun D _ => ?_) (fun u _ _ => ?_)
    · exact (prod_coe_sort P fun i => symbolWeight R b K i (f D i)).symm.le
    · exact (prod_pos fun _ _ => symbolWeight_pos hk _ _ _ _).le
  · have hu : 0 ≤ U := prod_nonneg fun _ _ => Nat.cast_nonneg _
    rw [mul_comm (Real.exp _)]
    refine mul_le_mul_of_nonneg_left ?_ hu
    have hsum : ∑ i ∈ P \ R, (Fintype.card (J i) : ℝ) ≤ n := by
      exact_mod_cast (sum_le_sum_of_subset_of_nonneg sdiff_subset
        (fun _ _ _ => Nat.zero_le _)).trans hn
    calc
      _ ≤ ∏ i ∈ P \ R, Real.exp ((Fintype.card (J i) : ℝ) / K) := by
        refine prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
        · have h : 1 ≤ (Fintype.card (J i) : ℝ) := by
            exact_mod_cast (Fintype.card_pos_iff.mpr ⟨b i⟩)
          exact add_nonneg zero_le_one (div_nonneg (sub_nonneg.mpr h) hk.le)
        · rw [add_comm]
          exact (add_le_add_left (div_le_div_of_nonneg_right
            (sub_le_self _ zero_le_one) hk.le) _).trans (Real.add_one_le_exp _)
      _ ≤ _ := by
        rw [← Real.exp_sum, ← sum_div]
        exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hsum hk.le)

theorem mean_log_le_log_mean {w : A → ℝ} (hs : 0 < S.card) (hw : ∀ D ∈ S, 0 < w D) :
    (∑ D ∈ S, Real.log (w D)) / S.card ≤ Real.log ((∑ D ∈ S, w D) / S.card) := by
  have hm : (0 : ℝ) < S.card := by exact_mod_cast hs
  have hn : ∑ _D ∈ S, (S.card : ℝ)⁻¹ = 1 := by
    rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hm.ne']
  have hj := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (p := w)
    (fun _ _ => inv_nonneg.mpr hm.le) hn hw
  simpa only [smul_eq_mul, ← mul_sum, div_eq_inv_mul] using hj

/-- The second display. The miss hypothesis is only needed on restricted coordinates. -/
theorem wordWeight_log [∀ i, DecidableEq (J i)] (hk : 1 ≤ K) (hs : 0 < S.card)
    (b : ∀ i, J i) (f : A → ∀ i, J i)
    (hm : ∀ i ∈ P \ R, K^2 * (((S.filter fun D => f D i ≠ b i).card) : ℝ) ≤ S.card) :
    let w := fun D => wordWeight P R b K (f D)
    Real.log ((∑ D ∈ S, w D) / S.card) ≥ (∑ D ∈ S, Real.log (w D)) / S.card ∧
    (∑ D ∈ S, Real.log (w D)) / S.card ≥ -((P.card : ℝ) * Real.log K) / K^2 ∧
    -((P.card : ℝ) * Real.log K) / K^2 ≥ -(P.card : ℝ) / K := by
  intro w
  have hk0 : 0 < K := lt_of_lt_of_le zero_lt_one hk
  have hlog := Real.log_nonneg hk
  have hs0 : (0 : ℝ) < S.card := by exact_mod_cast hs
  have hw (D : A) : 0 < w D := prod_pos fun _ _ => symbolWeight_pos hk0 _ _ _ _
  refine ⟨mean_log_le_log_mean hs (fun D _ => hw D), ?_, ?_⟩
  · have row (i : I) (hi : i ∈ P) : -(Real.log K / K^2) ≤
        (∑ D ∈ S, Real.log (symbolWeight R b K i (f D i))) / S.card := by
      by_cases hr : i ∈ R
      · simpa [symbolWeight, hr] using (div_nonneg hlog (sq_nonneg K))
      · have e (D : A) : Real.log (symbolWeight R b K i (f D i)) =
            if f D i ≠ b i then -Real.log K else 0 := by
          by_cases h : f D i = b i <;> simp [symbolWeight, h, hr, one_div]
        simp_rw [e]
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_neg, neg_div, neg_le_neg_iff,
          div_le_div_iff₀ hs0 (sq_pos_of_pos hk0)]
        linarith only [mul_le_mul_of_nonneg_right (hm i (mem_sdiff.mpr ⟨hi,hr⟩)) hlog]
    have e (D : A) : Real.log (w D) =
        ∑ i ∈ P, Real.log (symbolWeight R b K i (f D i)) :=
      Real.log_prod fun _ _ => (symbolWeight_pos hk0 _ _ _ _).ne'
    simp_rw [e]
    rw [sum_comm, sum_div]
    simpa only [sum_const, nsmul_eq_mul, mul_neg, ← mul_div_assoc, neg_div] using
      (sum_le_sum row)
  · rw [ge_iff_le, neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (sq_pos_of_pos hk0) hk0]
    have h : Real.log K ≤ K := by linarith only [Real.log_le_sub_one_of_pos hk0]
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) hk0.le

variable {V : Type} [Fintype V] {G : SimpleGraph V} {t : ℕ} {Q : Finset V}

/-- A minimum set is recovered from its unique representative in each packing block. -/
theorem representative_encoding (ht : MinSize G t) (hp : Pack G Q) (hc : Q.card = t) :
    ∃ f : Finset V → ∀ x, ↥(block G x),
      Set.InjOn (fun D (x : ↥Q) => f D x.val) ↑(sols G t) ∧
      ∀ D ∈ sols G t, ∀ x ∈ Q, ∀ y : ↥(block G x), (f D x = y ↔ y.val ∈ D) := by
  have ex (D : Finset V) (x : V) : ∃ y : ↥(block G x), D ∈ sols G t → y.val ∈ D := by
    by_cases h : D ∈ sols G t
    · obtain ⟨y,hy,had⟩ := (mem_sols.mp h).1 x
      exact ⟨⟨y,mem_block.mpr had⟩,fun _ => hy⟩
    · obtain ⟨y,hy⟩ := card_pos.mp (block_pos ht x)
      exact ⟨⟨y,hy⟩,fun he => (h he).elim⟩
  choose f hf using ex
  have full (D) (hD : D ∈ sols G t) : Q.image (fun x => (f D x).val) = D := by
    have hi : Set.InjOn (fun x => (f D x).val) ↑Q := by
      intro x hx z hz he
      change (f D x).val = (f D z).val at he
      have h : G.Adj x (f D z).val := he ▸ mem_block.mp (f D x).property
      exact hp hx hz h (mem_block.mp (f D z).property)
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x,_,rfl⟩ := mem_image.mp hy
      exact hf D x hD
    · rw [card_image_of_injOn hi, hc, (mem_sols.mp hD).2]
  refine ⟨f,?_,?_⟩
  · intro D hD E hE he
    rw [← full D hD,← full E hE]
    exact image_congr fun x hx => congrArg Subtype.val (congrFun he ⟨x,hx⟩)
  · intro D hD x hx y
    refine ⟨fun he => he ▸ hf D x hD, fun hy => ?_⟩
    rw [← full D hD] at hy
    obtain ⟨z,hz,he⟩ := mem_image.mp hy
    have had : G.Adj x (f D z).val := he.symm ▸ mem_block.mp y.property
    have : x = z := hp hx hz had (mem_block.mp (f D z).property)
    subst z
    exact Subtype.ext he

/-- Two symbols cannot both meet the frequency threshold in the same coordinate. -/
theorem favourite_unique {B : Type} [DecidableEq B] (hk : 2 ≤ K) (hs : 0 < S.card)
    (g : A → B) {b c : B}
    (hb : K^2 * (((S.filter fun D => g D ≠ b).card) : ℝ) ≤ S.card)
    (hc : K^2 * (((S.filter fun D => g D ≠ c).card) : ℝ) ≤ S.card) : b = c := by
  by_contra h
  have sub : S ⊆ (S.filter fun D => g D ≠ b) ∪ (S.filter fun D => g D ≠ c) := by
    intro D hd
    by_cases h1 : g D = b
    · exact mem_union_right _ (mem_filter.mpr ⟨hd,h1.symm ▸ h⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hd,h1⟩)
  have hsum : (S.card : ℝ) ≤ ((S.filter fun D => g D ≠ b).card : ℝ) +
      ((S.filter fun D => g D ≠ c).card : ℝ) := by
    exact_mod_cast (card_le_card sub).trans (card_union_le _ _)
  have hs0 : (0 : ℝ) < S.card := by exact_mod_cast hs
  have hk' : 4 ≤ K^2 := by nlinarith
  linarith only [hs0, hb, hc, mul_le_mul_of_nonneg_left hsum (sq_nonneg K),
    mul_le_mul_of_nonneg_right hk' hs0.le]

/-- A block incurs a penalty precisely when it contains a popular vertex absent from D. -/
def packingWeight (G : SimpleGraph V) (Q : Finset V) (t : ℕ) (K : ℝ) (D : Finset V) : ℝ :=
  ∏ x ∈ Q, if ∀ y ∈ popular G t K, G.Adj x y → y ∈ D then 1 else 1/K

/-- Realize the graph weights, on every minimum set, as weights of encoded words. -/
theorem packingWeight_encoding (ht : MinSize G t) (hp : Pack G Q) (hc : Q.card = t)
    (hk : 2 ≤ K) :
    let R' := uncovered G Q (popular G t K)
    ∃ (b : ∀ x, ↥(block G x)) (f : Finset V → ∀ x, ↥(block G x)),
      Set.InjOn (fun D (x : ↥Q) => f D x.val) ↑(sols G t) ∧
      (∀ x ∈ Q \ R', K^2 * ((((sols G t).filter fun D => f D x ≠ b x).card) : ℝ)
        ≤ (sols G t).card) ∧
      ∀ D ∈ sols G t, packingWeight G Q t K D = wordWeight Q R' b K (f D) := by
  intro R'
  obtain ⟨f,hi,hf⟩ := representative_encoding ht hp hc
  let C := popular G t K
  have ex (x : V) : ∃ y : ↥(block G x), x ∈ Q \ R' → y.val ∈ C := by
    by_cases hr : x ∈ Q \ R'
    · obtain ⟨hx,hout⟩ := mem_sdiff.mp hr
      have h : ¬ ∀ y ∈ C, ¬ G.Adj x y := fun hall => hout (mem_filter.mpr ⟨hx,hall⟩)
      push Not at h
      obtain ⟨y,hy,had⟩ := h
      exact ⟨⟨y,mem_block.mpr had⟩,fun _ => hy⟩
    · exact ⟨f ∅ x,fun h => (hr h).elim⟩
  choose b hb using ex
  have freq (x : V) (hx : x ∈ Q) (y : ↥(block G x)) (hy : y.val ∈ C) :
      K^2 * ((((sols G t).filter fun D => f D x ≠ y).card) : ℝ) ≤ (sols G t).card := by
    have he : ((sols G t).filter fun D => f D x ≠ y) =
        ((sols G t).filter fun D => y.val ∉ D) := by
      exact filter_congr fun D hD => not_congr (hf D hD x hx y)
    rw [he]
    exact (mem_filter.mp hy).2.le
  refine ⟨b,f,hi,fun x h => freq x (mem_sdiff.mp h).1 _ (hb x h),?_⟩
  intro D hD
  refine prod_congr rfl fun x hx => ?_
  have e : (∀ y ∈ C, G.Adj x y → y ∈ D) ↔ x ∈ R' ∨ f D x = b x := by
    by_cases hr : x ∈ R'
    · exact ⟨fun _ => Or.inl hr,fun _ y hy ha => ((mem_filter.mp hr).2 y hy ha).elim⟩
    have hbx := hb x (mem_sdiff.mpr ⟨hx,hr⟩)
    rw [or_iff_right hr, hf D hD x hx]
    refine ⟨fun h => h _ hbx (mem_block.mp (b x).property),?_⟩
    intro h y hy ha
    let z : ↥(block G x) := ⟨y,mem_block.mpr ha⟩
    have he : z = b x := favourite_unique hk (feasible ht).2 (fun D => f D x)
      (freq x hx z hy) (freq x hx _ hbx)
    change z.val ∈ D
    rw [he]
    exact h
  unfold symbolWeight
  by_cases h : ∀ y ∈ C, G.Adj x y → y ∈ D
  · rw [ite_eq_left h, ite_eq_left (e.mp h)]
  · rw [ite_eq_right h, ite_eq_right (mt e.mpr h)]

/-- First displayed chain for the minimum total dominating sets themselves. -/
theorem packingWeight_sum (ht : MinSize G t) (hp : Pack G Q) (hc : Q.card = t)
    (hk : 2 ≤ K) :
    let R' := uncovered G Q (popular G t K)
    let U := ∏ x ∈ R', ((block G x).card : ℝ)
    let Z := U * ∏ x ∈ Q \ R', (1 + (((block G x).card : ℝ) - 1) / K)
    (∑ D ∈ sols G t, packingWeight G Q t K D) ≤ Z ∧
      Z ≤ Real.exp ((Fintype.card V : ℝ) / K) * U := by
  obtain ⟨b,f,hi,_,he⟩ := packingWeight_encoding ht hp hc hk
  have hn : ∑ x ∈ Q, Fintype.card ↥(block G x) ≤ Fintype.card V := by
    simp only [Fintype.card_coe]
    have h := block_budget ht hp hc (A := Q) (Subset.refl _)
    omega
  have hr : uncovered G Q (popular G t K) ⊆ Q := filter_subset _ _
  rw [sum_congr rfl he]
  simpa only [Fintype.card_coe] using
    wordWeight_sum (show 0 < K by linarith) hr b f hi hn

/-- Second displayed chain with M equal to the actual number of minimum sets. -/
theorem packingWeight_log (ht : MinSize G t) (hp : Pack G Q) (hc : Q.card = t)
    (hk : 2 ≤ K) :
    let M := ((sols G t).card : ℝ)
    let w := packingWeight G Q t K
    Real.log ((∑ D ∈ sols G t, w D) / M) ≥ (∑ D ∈ sols G t, Real.log (w D)) / M ∧
    (∑ D ∈ sols G t, Real.log (w D)) / M ≥ -((t : ℝ) * Real.log K) / K^2 ∧
    -((t : ℝ) * Real.log K) / K^2 ≥ -(t : ℝ) / K := by
  obtain ⟨b,f,_,hm,he⟩ := packingWeight_encoding ht hp hc hk
  have hw := wordWeight_log (P := Q) (R := uncovered G Q (popular G t K))
    (show 1 ≤ K by linarith) (feasible ht).2 b f hm
  dsimp only at hw ⊢
  rw [hc] at hw
  rw [sum_congr rfl he, sum_congr rfl (fun D hd => congrArg Real.log (he D hd))]
  exact hw

end Forest.Sharp
