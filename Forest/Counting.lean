module

public import Forest.Basic

@[expose] public section

/-! Count solutions using one representative of every packing block.
The argument up to and including `few_free` only needs a tight packing. -/

noncomputable section
open Finset
open scoped Classical
namespace Forest

variable {V : Type} [Fintype V] {G : SimpleGraph V} {t : ℕ} {P : Finset V}

def block (G : SimpleGraph V) (x : V) : Finset V := univ.filter (G.Adj x)

@[simp] theorem mem_block {x y : V} : y ∈ block G x ↔ G.Adj x y := by
  simp [block]

theorem block_pos (ht : MinSize G t) (x : V) : 0 < (block G x).card := by
  obtain ⟨_, hd, _⟩ := ht.1
  obtain ⟨y, _, hy⟩ := hd x
  exact card_pos.mpr ⟨y, mem_block.mpr hy⟩

/-- Even the unused blocks consume at least one vertex apiece. -/
theorem block_budget (ht : MinSize G t) (hp : Pack G P) (hc : P.card = t)
    {A : Finset V} (ha : A ⊆ P) :
    (∑ x ∈ A, (block G x).card) + t ≤ Fintype.card V + A.card := by
  have hdis : (P : Set V).PairwiseDisjoint (block G) := by
    intro x hx y hy hne
    exact Finset.disjoint_left.mpr fun _ hx' hy' =>
      hne (hp hx hy (mem_block.mp hx') (mem_block.mp hy'))
  have hall : ∑ x ∈ P, (block G x).card ≤ Fintype.card V := by
    rw [← card_biUnion hdis]
    exact card_le_univ _
  have hrest : (P \ A).card ≤ ∑ x ∈ P \ A, (block G x).card := by
    rw [card_eq_sum_ones]
    exact sum_le_sum fun x _ => block_pos ht x
  rw [card_sdiff_of_subset ha] at hrest
  rw [← sum_sdiff ha] at hall
  omega

/-- Pick a compulsory vertex whenever there is one. For each solution the
representatives are distinct by packing, and exhaust it by cardinality. -/
theorem sols_le_prod_blocks (hp : Pack G P) (hc : P.card = t) :
    (sols G t).card ≤ ∏ x ∈ P ∩ free G t, (block G x).card := by
  let A := P ∩ free G t
  have hchoose (D : ↥(sols G t)) (x : V) :
      ∃ y, y ∈ D.val ∧ G.Adj x y ∧ (x ∉ free G t → y ∈ core G t) := by
    by_cases hx : x ∈ free G t
    · obtain ⟨y, hy, hxy⟩ := (mem_sols.mp D.property).1 x
      exact ⟨y, hy, hxy, fun h => False.elim (h hx)⟩
    · simp only [free, mem_filter, mem_univ, true_and] at hx
      push Not at hx
      obtain ⟨y, hy, hxy⟩ := hx
      exact ⟨y, (mem_filter.mp hy).2 D.val D.property, hxy, fun _ => hy⟩
  choose f hf using hchoose
  have hfull (D : ↥(sols G t)) : P.image (f D) = D.val := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x, _, rfl⟩ := mem_image.mp hy
      exact (hf D x).1
    · have hi : Set.InjOn (f D) P := by
        intro x hx y hy he
        exact hp hx hy (he ▸ (hf D x).2.1) (hf D y).2.1
      rw [card_image_of_injOn hi, hc, (mem_sols.mp D.property).2]
  let encode : ↥(sols G t) → ((x : ↥A) → ↥(block G x.val)) :=
    fun D x => ⟨f D x.val, mem_block.mpr (hf D x.val).2.1⟩
  have hinj : Function.Injective encode := by
    intro D E he
    apply Subtype.ext
    apply eq_of_subset_of_card_le
    · intro y hy
      rw [← hfull D] at hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      by_cases hfree : x ∈ free G t
      · have heq : f D x = f E x :=
          congrArg Subtype.val (congrFun he ⟨x, mem_inter.mpr ⟨hx, hfree⟩⟩)
        rw [heq]
        exact (hf E x).1
      · exact (mem_filter.mp ((hf D x).2.2 hfree)).2 E.val E.property
    · rw [(mem_sols.mp D.property).2, (mem_sols.mp E.property).2]
  have h := Fintype.card_le_of_injective encode hinj
  rw [Fintype.card_pi] at h
  simp only [Fintype.card_coe] at h
  exact h.trans_eq (prod_coe_sort A fun x => (block G x).card)

theorem block_card_eq_degree [DecidableRel G.Adj] (x : V) :
    (block G x).card = G.degree x := by
  have he : block G x = G.neighborFinset x := by
    ext y
    simp only [mem_block, SimpleGraph.mem_neighborFinset]
  rw [he, SimpleGraph.card_neighborFinset_eq_degree]

theorem degree_budget [DecidableRel G.Adj] (ht : MinSize G t)
    (hp : Pack G P) (hc : P.card = t) {A : Finset V} (ha : A ⊆ P) :
    (∑ x ∈ A, G.degree x) + t ≤ Fintype.card V + A.card := by
  simpa only [block_card_eq_degree] using block_budget ht hp hc ha

theorem sum_degree_le {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {t : ℕ} {P : Finset V} (ht : MinSize G t) (hp : Pack G P) (hc : P.card = t) :
    (∑ p ∈ P ∩ free G t, G.degree p) + (t - (P ∩ free G t).card) ≤ Fintype.card V := by
  have ha : P ∩ free G t ⊆ P := inter_subset_left
  have hb := degree_budget ht hp hc ha
  have hr := card_le_card ha
  omega

omit [Fintype V] in
theorem log_le_sum_of_prod {A : Finset V} {d : V → ℕ} {m : ℕ}
    (hm : 0 < m) (hd : ∀ x ∈ A, 0 < d x) (hprod : m ≤ ∏ x ∈ A, d x) :
    Real.log m ≤ ∑ x ∈ A, Real.log (d x) := by
  have hd' (x : V) (hx : x ∈ A) : 0 < (d x : ℝ) := by exact_mod_cast hd x hx
  rw [← Real.log_prod (fun x hx => (hd' x hx).ne')]
  apply Real.log_le_log (by exact_mod_cast hm)
  exact_mod_cast hprod

theorem log_card_le_sum [DecidableRel G.Adj] (ht : MinSize G t) (hp : Pack G P)
    (hc : P.card = t) :
    Real.log (sols G t).card ≤ ∑ p ∈ P ∩ free G t, Real.log (G.degree p) := by
  have hm : 0 < (sols G t).card := by
    obtain ⟨D, hd⟩ := ht.1
    exact card_pos.mpr ⟨D, mem_sols.mpr hd⟩
  simpa only [block_card_eq_degree] using
    log_le_sum_of_prod hm (fun x _ => block_pos ht x) (sols_le_prod_blocks hp hc)

omit [Fintype V] in
/-- Two copies of every variable degree and enough units to reach t terms.
The tangent inequality for log at B proves AM-GM without a nonempty-variable
hypothesis. -/
theorem score_le_zero_of_budget {A : Finset V} {d : V → ℕ} {n m : ℕ}
    (ht : 0 < t) (htn : t ≤ n) (hm : 0 < m) (hd : ∀ x ∈ A, 0 < d x)
    (hprod : m ≤ ∏ x ∈ A, d x) (hsum : (∑ x ∈ A, d x) + t ≤ n + A.card)
    (hsize : 2 * A.card ≤ t) : score n t m ≤ 0 := by
  let B : ℝ := (2 * (n : ℝ) - t) / t
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have htn' : (t : ℝ) ≤ n := by exact_mod_cast htn
  have hb : 0 < B := div_pos (by linarith) ht'
  have bt : (t : ℝ) * B = 2 * (n : ℝ) - t := by
    dsimp [B]
    field_simp
  have hsize' : (0 : ℝ) ≤ t - 2 * (A.card : ℝ) := by
    apply sub_nonneg.mpr
    exact_mod_cast hsize
  have hsum' : (∑ x ∈ A, (d x : ℝ)) + t ≤ (n : ℝ) + A.card := by
    exact_mod_cast hsum
  have hd' (x : V) (hx : x ∈ A) : 0 < (d x : ℝ) := by exact_mod_cast hd x hx
  have hl := log_le_sum_of_prod hm hd hprod
  have hvar : ∑ x ∈ A, (Real.log (d x) - Real.log B) ≤
      ∑ x ∈ A, ((d x : ℝ) / B - 1) := by
    apply sum_le_sum
    intro x hx
    rw [← Real.log_div (hd' x hx).ne' hb.ne']
    exact Real.log_le_sub_one_of_pos (div_pos (hd' x hx) hb)
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← sum_div] at hvar
  have hone := Real.log_le_sub_one_of_pos (div_pos one_pos hb)
  rw [Real.log_div one_ne_zero hb.ne', Real.log_one] at hone
  have hfill := mul_le_mul_of_nonneg_left hone hsize'
  have hbudget : (2 * (∑ x ∈ A, (d x : ℝ)) + (t - 2 * (A.card : ℝ))) / B ≤ t :=
    (div_le_iff₀ hb).mpr (by linarith)
  rw [add_div, mul_div_assoc, sub_div, ← mul_one_div (t : ℝ) B,
      ← mul_one_div (2 * (A.card : ℝ)) B] at hbudget
  change Real.log m / t - Real.log B / 2 ≤ 0
  rw [sub_nonpos, div_le_div_iff₀ ht' (by norm_num : (0 : ℝ) < 2)]
  linarith only [hl, hvar, hfill, hbudget]

theorem few_free (ht : MinSize G t) (ht0 : 0 < t) (hp : Pack G P)
    (hc : P.card = t) (h : 2 * (P ∩ free G t).card ≤ t) :
    score (Fintype.card V) t (sols G t).card ≤ 0 := by
  have hm : 0 < (sols G t).card := by
    obtain ⟨D, hd⟩ := ht.1
    exact card_pos.mpr ⟨D, mem_sols.mpr hd⟩
  exact score_le_zero_of_budget ht0 (hc ▸ card_le_univ P) hm (fun x _ => block_pos ht x)
    (sols_le_prod_blocks hp hc) (block_budget ht hp hc inter_subset_left) h

end Forest
