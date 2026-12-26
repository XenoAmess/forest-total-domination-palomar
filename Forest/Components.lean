module

public import Forest.Main

@[expose] public section

/-!
# Passing from forests to trees

Split a disconnected forest along a union of components. Restriction
identifies its minimum total dominating sets with pairs of minimum sets on
the two sides. A supporting line for the logarithm bounds the score of the
forest by the larger of the two scores.
-/

noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Forest
namespace Split

variable {V : Type} {G : SimpleGraph V} {S : Set V} {t : ℕ}

/-- Restriction of a vertex set to an induced graph. -/
def cut (S : Set V) (D : Finset V) : Finset S :=
  D.subtype (· ∈ S)

lemma mem_cut {x : S} {D : Finset V} : x ∈ cut S D ↔ x.val ∈ D :=
  mem_subtype

lemma cut_card (S : Set V) (D : Finset V) :
    (cut S D).card + (cut Sᶜ D).card = D.card := by
  unfold cut
  rw [card_subtype, card_subtype]
  simpa only [Set.mem_compl_iff] using card_filter_add_card_filter_not (s := D) (· ∈ S)

def combine (S : Set V) (A : Finset S) (B : Finset ↥(Sᶜ : Set V)) : Finset V :=
  A.map (Function.Embedding.subtype _) ∪ B.map (Function.Embedding.subtype _)

lemma combine_card (A : Finset S) (B : Finset ↥(Sᶜ : Set V)) :
    (combine S A B).card = A.card + B.card := by
  unfold combine
  rw [card_union_of_disjoint, card_map, card_map]
  exact disjoint_left.mpr fun _ ha hb =>
    (B.property_of_mem_map_subtype hb) (A.property_of_mem_map_subtype ha)

lemma cut_combine (A : Finset S) (B : Finset ↥(Sᶜ : Set V)) :
    cut S (combine S A B) = A ∧ cut Sᶜ (combine S A B) = B := by
  constructor
  · ext x
    rw [mem_cut, combine, mem_union, or_iff_left (B.notMem_map_subtype_of_not_property
      (show x.val ∉ Sᶜ from fun h => h x.property))]
    exact mem_map' (Function.Embedding.subtype _)
  · ext x
    rw [mem_cut, combine, mem_union, or_iff_right (A.notMem_map_subtype_of_not_property
      (show x.val ∉ S from x.property))]
    exact mem_map' (Function.Embedding.subtype _)

lemma combine_cut (S : Set V) (D : Finset V) :
    combine S (cut S D) (cut Sᶜ D) = D := by
  unfold combine cut
  rw [subtype_map, subtype_map]
  ext x
  simp only [mem_union, mem_filter, Set.mem_compl_iff]
  tauto

lemma combine_dom {A : Finset S} {B : Finset ↥(Sᶜ : Set V)} (ha : Dom (G.induce S) A)
    (hb : Dom (G.induce Sᶜ) B) : Dom G (combine S A B) := by
  intro x
  by_cases hx : x ∈ S
  · obtain ⟨y, hy, hxy⟩ := ha ⟨x, hx⟩
    refine ⟨y.val, ?_, hxy⟩
    rw [combine, mem_union]
    exact .inl (mem_map.mpr ⟨y, hy, rfl⟩)
  · obtain ⟨y, hy, hxy⟩ := hb ⟨x, hx⟩
    refine ⟨y.val, ?_, hxy⟩
    rw [combine, mem_union]
    exact .inr (mem_map.mpr ⟨y, hy, rfl⟩)

lemma cut_dom {D : Finset V} (hd : Dom G D)
    (cl : ∀ x y, G.Adj x y → x ∈ S → y ∈ S) : Dom (G.induce S) (cut S D) := by
  intro x
  obtain ⟨y, hy, hxy⟩ := hd x.val
  exact ⟨⟨y, cl _ _ hxy x.property⟩, mem_cut.mpr hy, hxy⟩

lemma split_min (ht : MinSize G t) (cl : ∀ x y, G.Adj x y → (x ∈ S ↔ y ∈ S)) :
    ∃ i j, i + j = t ∧ MinSize (G.induce S) i ∧ MinSize (G.induce Sᶜ) j := by
  obtain ⟨D, hd, cd⟩ := ht.1
  have ha := cut_dom (S := S) hd (fun x y h => (cl x y h).mp)
  have hb := cut_dom (S := Sᶜ) hd (fun x y h => mt (cl x y h).mpr)
  have ce := (cut_card S D).trans cd
  refine ⟨_, _, ce, ⟨⟨_, ha, rfl⟩, ?_⟩, ⟨⟨_, hb, rfl⟩, ?_⟩⟩
  · intro A hA
    have h := ht.2 _ (combine_dom hA hb)
    rw [combine_card] at h
    omega
  · intro B hB
    have h := ht.2 _ (combine_dom ha hB)
    rw [combine_card] at h
    omega

variable [Fintype V]

/-- Product formula for minimum sets across an arbitrary cut with no crossing edge. -/
theorem count_product {i j : ℕ} (cl : ∀ x y, G.Adj x y → (x ∈ S ↔ y ∈ S))
    (hi : MinSize (G.induce S) i) (hj : MinSize (G.induce Sᶜ) j) :
    (sols G (i+j)).card = (sols (G.induce S) i).card * (sols (G.induce Sᶜ) j).card := by
  rw [← card_product]
  refine card_bij (fun D _ => (cut S D, cut Sᶜ D)) ?_ ?_ ?_
  · intro D hD
    obtain ⟨hd, cd⟩ := mem_sols.mp hD
    have ha := cut_dom (S := S) hd (fun x y h => (cl x y h).mp)
    have hb := cut_dom (S := Sᶜ) hd (fun x y h => mt (cl x y h).mpr)
    have ca := hi.2 _ ha
    have cb := hj.2 _ hb
    have cc := cut_card S D
    exact mem_product.mpr ⟨mem_sols.mpr ⟨ha, show (cut S D).card = i by omega⟩,
      mem_sols.mpr ⟨hb, show (cut Sᶜ D).card = j by omega⟩⟩
  · intro A _ B _ h
    have e := congrArg (fun z : Finset S × Finset ↥(Sᶜ : Set V) => combine S z.1 z.2) h
    simpa only [combine_cut] using e
  · rintro ⟨A,B⟩ hab
    obtain ⟨ha, ca⟩ := mem_sols.mp (mem_product.mp hab).1
    obtain ⟨hb, cb⟩ := mem_sols.mp (mem_product.mp hab).2
    refine ⟨combine S A B, mem_sols.mpr ⟨combine_dom ha hb, ?_⟩, ?_⟩
    · exact (combine_card A B).trans (congrArg₂ Nat.add ca cb)
    · exact Prod.ext (cut_combine A B).1 (cut_combine A B).2

lemma positive_size {V : Type} {G : SimpleGraph V} {i : ℕ} (hi : MinSize G i)
    (x : V) : 0 < i := by
  obtain ⟨D, hd, cd⟩ := hi.1
  obtain ⟨y, hy, _⟩ := hd x
  exact cd ▸ card_pos.mpr ⟨y, hy⟩

/-- A disconnected graph splits into nonempty smaller instances. -/
lemma reduce_size (hg : G.IsAcyclic) (ht : MinSize G t) (ht0 : 0 < t)
    (hd : ¬ G.Connected) :
    ∃ n₁ n₂ i j a b, HasStats n₁ i a ∧ HasStats n₂ j b ∧
      n₁ + n₂ = Fintype.card V ∧ i + j = t ∧ a*b = (sols G t).card := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (ht0.trans_le (feasible ht).1)
  have hnc : ¬ ∀ x y, G.Reachable x y := fun h => hd ((connected_iff G).mpr ⟨h,hne⟩)
  obtain ⟨x, y, hxy⟩ := not_forall.mp hnc |>.imp fun _ => not_forall.mp
  let S : Set V := {v | G.Reachable x v}
  have hx : x ∈ S := Reachable.rfl
  have hy : y ∈ Sᶜ := hxy
  have cl (u v) (h : G.Adj u v) : u ∈ S ↔ v ∈ S :=
    ⟨fun hu => Reachable.trans hu h.reachable, fun hv => Reachable.trans hv h.reachable.symm⟩
  obtain ⟨i,j,c,hi,hj⟩ := split_min ht cl
  refine ⟨_, _, i, j, _, _, ⟨S, inferInstance, G.induce S, hg.induce S, rfl,
    positive_size hi ⟨x, hx⟩, hi, rfl⟩, ⟨↥(Sᶜ : Set V), inferInstance, G.induce Sᶜ, hg.induce _,
    rfl, positive_size hj ⟨y, hy⟩, hj, rfl⟩, ?_, c, ?_⟩
  · have h := cut_card S (univ : Finset V)
    simpa [cut] using h
  · rw [← c, count_product cl hi hj]

lemma tangent {n i a : ℕ} {z r : ℝ} (hi : 0 < i) (hn : i ≤ n) (hr : 0 < r)
    (hs : score n i a < z) :
    Real.log a < (z + Real.log r / 2) * i + ((2 * (n : ℝ) - i) / r - i) / 2 := by
  have hi' : 0 < (i : ℝ) := by exact_mod_cast hi
  have hn' : (i : ℝ) ≤ n := by exact_mod_cast hn
  let d := (2 * (n : ℝ) - i) / i
  have hd : 0 < d := div_pos (by linarith) hi'
  have h := Real.log_le_sub_one_of_pos (div_pos hd hr)
  rw [Real.log_div hd.ne' hr.ne'] at h
  have h' := mul_le_mul_of_nonneg_right h hi'.le
  have hd' : d / r * i = (2 * (n : ℝ) - i) / r := by unfold d; field_simp
  rw [sub_mul, sub_mul, hd'] at h'
  change Real.log a / i - Real.log d / 2 < z at hs
  have u := (div_lt_iff₀ hi').mp (sub_lt_iff_lt_add.mp hs)
  linarith

/-- The score of a disjoint union cannot exceed both constituent scores. -/
theorem score_product {n₁ n₂ i j a b : ℕ} (h₁ : HasStats n₁ i a) (h₂ : HasStats n₂ j b) :
    score (n₁+n₂) (i+j) (a*b) ≤ max (score n₁ i a) (score n₂ j b) := by
  obtain ⟨hi,hni,ha⟩ := h₁.facts
  obtain ⟨hj,hnj,hb⟩ := h₂.facts
  have hi' : 0 < (i : ℝ) := by exact_mod_cast hi
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hn₁' : (i : ℝ) ≤ n₁ := by exact_mod_cast hni
  have hn₂' : (j : ℝ) ≤ n₂ := by exact_mod_cast hnj
  let r := (2 * ((n₁:ℝ) + n₂) - (i + j)) / (i + j)
  let z := score (n₁+n₂) (i+j) (a*b)
  have ht : 0 < (i:ℝ) + j := by positivity
  have hp : 0 < 2 * ((n₁:ℝ) + n₂) - (i+j) := by linarith
  have hr : 0 < r := div_pos hp ht
  have balance : (2 * (n₁:ℝ) - i) / r + (2 * (n₂:ℝ) - j) / r = (i:ℝ) + j := by
    rw [← add_div, show 2 * (n₁:ℝ) - i + (2 * n₂ - j) =
      2 * (n₁ + n₂) - (i + j) by ring]
    unfold r
    field_simp
  have identity : (z + Real.log r / 2) * ((i:ℝ) + j) = Real.log a + Real.log b := by
    unfold z score
    push_cast
    rw [Real.log_mul ha'.ne' hb'.ne']
    unfold r
    rw [sub_add_cancel, div_mul_cancel₀ _ ht.ne']
  by_contra! h
  rw [max_lt_iff] at h
  have ht₁ := tangent hi hni hr (show score n₁ i a < z from h.1)
  have ht₂ := tangent hj hnj hr (show score n₂ j b < z from h.2)
  linarith

end Split

/-- Component reduction for the normalized count. -/
theorem tree_reduction {n t m : ℕ} (hs : HasStats n t m) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (u : ℕ),
      G.IsAcyclic ∧ G.Connected ∧ 0 < u ∧ MinSize G u ∧
      Fintype.card V ≤ n ∧ u ≤ t ∧ score n t m ≤ score (Fintype.card V) u (sols G u).card := by
  induction t using Nat.strong_induction_on generalizing n m with
  | ind t ih =>
    obtain ⟨V, iV, G, hg, rfl, ht0, ht, rfl⟩ := hs
    by_cases h : G.Connected
    · exact ⟨V, iV, G, t, hg, h, ht0, ht, le_rfl, le_rfl, le_rfl⟩
    obtain ⟨n₁, n₂, i, j, a, b, h₁, h₂, hn, ht', hm⟩ := Split.reduce_size hg ht ht0 h
    have bound := Split.score_product h₁ h₂
    rw [hn, ht', hm] at bound
    have hi := h₁.facts.1
    have hj := h₂.facts.1
    rcases le_total (score n₁ i a) (score n₂ j b) with hle | hle
    · obtain ⟨W, iW, H, u, ha, hc, hu, hm', hnw, hut, he⟩ := ih j (by omega) h₂
      rw [max_eq_right hle] at bound
      exact ⟨W, iW, H, u, ha, hc, hu, hm', by omega, by omega, bound.trans he⟩
    · obtain ⟨W, iW, H, u, ha, hc, hu, hm', hnw, hut, he⟩ := ih i (by omega) h₁
      rw [max_eq_left hle] at bound
      exact ⟨W, iW, H, u, ha, hc, hu, hm', by omega, by omega, bound.trans he⟩

/-- Logarithmic scores realized by nontrivial finite trees. -/
def treeValues : Set ℝ :=
  {z | ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (u : ℕ),
    G.IsAcyclic ∧ G.Connected ∧ 0 < u ∧ MinSize G u ∧
    score (Fintype.card V) u (sols G u).card = z}

/-- Restriction to trees does not change the supremum. -/
theorem normalized_tree_supremum : IsLUB (Real.exp '' treeValues) (Real.exp L) := by
  constructor
  · rintro _ ⟨_, ⟨V, iV, G, u, hg, _, hu, h, rfl⟩, rfl⟩
    exact Real.exp_le_exp.mpr (score_le ⟨V, iV, G, hg, rfl, hu, h, rfl⟩)
  · intro y hy
    apply normalized_supremum.2
    rintro _ ⟨_, ⟨n,t,m,hs,rfl⟩, rfl⟩
    obtain ⟨V, iV, G, u, hg, hc, hu, h, _, _, bound⟩ := tree_reduction hs
    exact (Real.exp_le_exp.mpr bound).trans (hy ⟨_, ⟨V, iV, G, u, hg, hc, hu, h, rfl⟩, rfl⟩)

end Forest
