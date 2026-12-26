module

public import Forest.Main

@[expose] public section

/-! Convert pinned minimum covers into ordinary minimum total dominating sets. -/
noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Forest
namespace Sep
variable {V : Type} [Fintype V] {G : SimpleGraph V} {v : V} {t : ℕ}
variable {D : Finset V} {F : Finset (Finset V)}

def Family (F : Finset (Finset V)) (R : Finset V → Prop) (t : ℕ) :=
  F.Nonempty ∧ (∀ D ∈ F, R D ∧ D.card = t) ∧ ∀ D, R D → t ≤ D.card

theorem ordinary (hg : G.IsAcyclic) (ht : 0 < t) (h : Family F (Dom G) t) :
    ∃ m, HasStats (Fintype.card V) t m ∧ F.card ≤ m := by
  obtain ⟨⟨D,hd⟩,hall,hmin⟩ := h
  exact ⟨_, ⟨V,_,G,hg,rfl,ht,⟨⟨D,hall _ hd⟩,hmin⟩,rfl⟩,
    card_le_card (fun X hx => mem_sols.mpr (hall X hx))⟩

def leaf (G : SimpleGraph V) (v : V) := Glue.joined G (⊥ : SimpleGraph Unit) v ()

omit [Fintype V] in
lemma forest_leaf (hg : G.IsAcyclic) (v : V) : (leaf G v).IsAcyclic := by
  apply Glue.joined_acyclic hg
  exact isAcyclic_iff_forall_adj_isBridge.mpr (by simp)

def liftF (D : Finset V) : Finset (V ⊕ Unit) :=
  D.map (Function.Embedding.inl)
def dropF (E : Finset (V ⊕ Unit)) : Finset V :=
  univ.filter fun x => Sum.inl x ∈ E

omit [Fintype V] in
@[simp] lemma in_lift {x : V} : Sum.inl x ∈ liftF D ↔ x ∈ D := by
  simp [liftF]
omit [Fintype V] in
@[simp] lemma out_lift : Sum.inr () ∉ liftF D := by simp [liftF]
@[simp] lemma drop_lift : dropF (liftF D) = D := by ext; simp [dropF]
omit [Fintype V] in
@[simp] lemma size_lift : (liftF D).card = D.card := card_map _

lemma leaf_dom {E : Finset (V ⊕ Unit)} :
    Dom (leaf G v) E ↔ v ∈ dropF E ∧
      ∀ x, (∃ y ∈ dropF E, G.Adj x y) ∨ (x = v ∧ Sum.inr () ∈ E) := by
  have ll (x y : V) : (leaf G v).Adj (.inl x) (.inl y) ↔ G.Adj x y := by
    simp [leaf, Glue.joined, edge_adj]; rfl
  have lr (x : V) : (leaf G v).Adj (.inl x) (.inr ()) ↔ x = v := by
    simp [leaf, Glue.joined, edge_adj]; exact fun h => False.elim h
  constructor
  · intro h
    constructor
    · obtain ⟨y,hy,he⟩ := h (.inr ())
      rcases y with y | ⟨⟩
      · obtain rfl := (lr y).mp he.symm
        simpa [dropF] using hy
      · exact (he.ne rfl).elim
    · intro x
      obtain ⟨y,hy,he⟩ := h (.inl x)
      rcases y with y | ⟨⟩
      · exact .inl ⟨y,by simpa [dropF] using hy,(ll x y).mp he⟩
      · exact .inr ⟨(lr x).mp he,hy⟩
  · rintro ⟨hv,h⟩ (x | ⟨⟩)
    · rcases h x with ⟨y,hy,he⟩ | ⟨rfl,hy⟩
      · exact ⟨.inl y,(mem_filter.mp hy).2,(ll x y).mpr he⟩
      · exact ⟨.inr (),hy,(lr x).mpr rfl⟩
    · exact ⟨.inl v,(mem_filter.mp hv).2,((lr v).mpr rfl).symm⟩

/-- A leaf forces membership. Its only other use can be replaced by an old neighbour. -/
theorem force (hg : G.IsAcyclic) (ht : 0 < t)
    (h : Family F (fun D => v ∈ D ∧ Dom G D) t) :
    ∃ m, HasStats (Fintype.card V + 1) t m ∧ F.card ≤ m := by
  obtain ⟨⟨D,hd⟩,hall,hmin⟩ := h
  obtain ⟨y,_,hy⟩ := (hall D hd).1.2 v
  have hf : Family (F.image liftF) (Dom (leaf G v)) t := by
    refine ⟨⟨_,mem_image_of_mem _ hd⟩,?_,?_⟩
    · intro E he
      obtain ⟨A,ha,rfl⟩ := mem_image.mp he
      obtain ⟨⟨hv,hA⟩,hc⟩ := hall A ha
      rw [size_lift,leaf_dom,drop_lift]
      exact ⟨⟨hv,fun x => .inl (hA x)⟩,hc⟩
    · intro E he
      obtain ⟨hv,hcov⟩ := leaf_dom.mp he
      have sub : liftF (dropF E) ⊆ E := by
        intro x hx
        obtain ⟨z,hz,rfl⟩ := mem_map.mp hx
        exact (mem_filter.mp hz).2
      by_cases hm : Sum.inr () ∈ E
      · have hs := card_le_card (insert_subset hm sub)
        rw [card_insert_of_notMem out_lift,size_lift] at hs
        refine (hmin (insert y (dropF E)) ⟨mem_insert_of_mem hv,?_⟩).trans
          ((card_insert_le ..).trans hs)
        intro x
        rcases hcov x with ⟨z,hz,hxz⟩ | ⟨rfl,_⟩
        · exact ⟨z,mem_insert_of_mem hz,hxz⟩
        · exact ⟨y,mem_insert_self ..,hy⟩
      · have hs := card_le_card sub
        rw [size_lift] at hs
        exact (hmin _ ⟨hv,fun x => (hcov x).resolve_right (fun e => hm e.2)⟩).trans hs
  obtain ⟨m,hs,hm⟩ := ordinary (forest_leaf hg v) ht hf
  rw [card_image_of_injective _ (show Function.Injective (@liftF V) from
    fun x y he => by simpa using congrArg dropF he)] at hm
  exact ⟨m,by simpa using hs,hm⟩

/-- A two-edge tail both forces the root (up to exchange) and supplies its neighbour. -/
theorem waive (hg : G.IsAcyclic)
    (h : Family F (fun D => v ∈ D ∧ ∀ x, x ≠ v → ∃ y ∈ D, G.Adj x y) t) :
    ∃ m, HasStats (Fintype.card V + 2) (t+1) m ∧ F.card ≤ m := by
  let f := fun D : Finset V => insert (Sum.inr ()) (liftF D)
  have hdrop (D : Finset V) : dropF (f D) = D := by ext; simp [f,dropF]
  obtain ⟨⟨D,hd⟩,hall,hmin⟩ := h
  have hf : Family (F.image f) (fun E => Sum.inr () ∈ E ∧ Dom (leaf G v) E) (t+1) := by
    refine ⟨⟨_,mem_image_of_mem _ hd⟩,?_,?_⟩
    · intro E he
      obtain ⟨A,ha,rfl⟩ := mem_image.mp he
      obtain ⟨⟨hv,hA⟩,hc⟩ := hall A ha
      change (Sum.inr () ∈ f A ∧ Dom (leaf G v) (f A)) ∧ _
      rw [leaf_dom,hdrop]
      refine ⟨⟨mem_insert_self ..,hv,fun x => ?_⟩,by simp [f,hc]⟩
      by_cases he : x = v
      · exact .inr ⟨he,mem_insert_self ..⟩
      · exact .inl (hA x he)
    · rintro E ⟨hm,he⟩
      obtain ⟨hv,hcov⟩ := leaf_dom.mp he
      have sub : liftF (dropF E) ⊆ E := by
        intro x hx
        obtain ⟨z,hz,rfl⟩ := mem_map.mp hx
        exact (mem_filter.mp hz).2
      have hs := card_le_card (insert_subset hm sub)
      rw [card_insert_of_notMem out_lift,size_lift] at hs
      exact (Nat.add_le_add_right (hmin _ ⟨hv,fun x hx =>
        (hcov x).resolve_right (fun e => hx e.1)⟩) 1).trans hs
  obtain ⟨m,hs,hm⟩ := force (forest_leaf hg v) (by omega) hf
  rw [card_image_of_injective _ (show Function.Injective f from Function.LeftInverse.injective hdrop)] at hm
  exact ⟨m,by simpa [Nat.add_assoc] using hs,hm⟩
end Sep
end Forest
