module

public import Forest.Packing

@[expose] public section

/-!
A checked witness from Omar's Theorem 1.4. Only a lower bound on the
multiplicity of the minimum sets is needed. All finite checks below use
kernel reduction, with seven and fifteen partial solutions checked separately.
-/

namespace Forest
open Finset

namespace DoubleHub

abbrev Vertex := Fin 19

/-- Path 0,1,2,3 with two pendant paths of length three at 0 and three at 3. -/
def parent (x : Vertex) : Vertex :=
  if x = 4 ∨ x = 7 then 0
  else if x = 10 ∨ x = 13 ∨ x = 16 then 3
  else x - 1

def tree : SimpleGraph Vertex where
  Adj x y := (y < x ∧ parent x = y) ∨ (x < y ∧ parent y = x)
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun x h => (lt_irrefl x) (h.elim And.left And.left)⟩

instance : DecidableRel tree.Adj := fun x y => by unfold tree; dsimp; infer_instance

/-- The largest vertex of a cycle would have two distinct parents. -/
theorem acyclic : tree.IsAcyclic := by
  intro v p hp
  obtain ⟨x, hx, hmax⟩ := p.support.toFinset.exists_max_image id
    ⟨v, List.mem_toFinset.mpr p.start_mem_support⟩
  have hx' := List.mem_toFinset.mp hx
  let q := p.rotate x hx'
  have hq : q.IsCycle := hp.rotate hx'
  have parent_eq (y : Vertex) (hy : y ∈ q.support) (hadj : tree.Adj x y) : parent x = y := by
    have hle : y ≤ x :=
      hmax y (List.mem_toFinset.mpr ((p.mem_support_rotate_iff x hx').mp hy))
    exact (hadj.resolve_right fun h => (not_lt_of_ge hle) h.1).2
  exact hq.snd_ne_penultimate
    ((parent_eq q.snd (q.getVert_mem_support 1) (q.adj_snd hq.not_nil)).symm.trans
      (parent_eq q.penultimate (q.getVert_mem_support (q.length - 1))
        (q.adj_penultimate hq.not_nil).symm))

def packing : Finset Vertex := {1,2,5,6,8,9,11,12,14,15,17,18}

/-- The unique packing neighbour of each candidate. -/
def owner (x : Vertex) : Vertex :=
  if x < 4 then if x = 0 ∨ x = 2 then 1 else 2
  else if x.val % 3 = 0 then x - 1 else x + 1

theorem packed : Pack tree packing := by
  have cert : ∀ x ∈ packing, ∀ z, tree.Adj x z → x = owner z := by decide +kernel
  intro x hx y hy z h₁ h₂
  exact (cert x hx z h₁).trans (cert y hy z h₂).symm

/-- The two collections choose from disjoint sets of vertices. Each
contains the support vertices on its side, one neighbour of each
support vertex, and one vertex to dominate the opposite internal vertex. -/
def leftSide : Finset Vertex := {1,3,4,5,6,7,8,9}
def rightSide : Finset Vertex := {0,2,10,11,12,13,14,15,16,17,18}

def left : Finset (Finset Vertex) :=
  {{1,4,5,7,8}, {1,4,5,8,9}, {1,5,6,7,8}, {1,5,6,8,9},
   {3,4,5,7,8}, {3,4,5,8,9}, {3,5,6,7,8}}

def right : Finset (Finset Vertex) :=
  {{2,10,11,13,14,16,17}, {2,10,11,13,14,17,18}, {2,10,11,14,15,16,17},
   {2,10,11,14,15,17,18}, {2,11,12,13,14,16,17}, {2,11,12,13,14,17,18},
   {2,11,12,14,15,16,17}, {2,11,12,14,15,17,18}, {0,10,11,13,14,16,17},
   {0,10,11,13,14,17,18}, {0,10,11,14,15,16,17}, {0,10,11,14,15,17,18},
   {0,11,12,13,14,16,17}, {0,11,12,13,14,17,18}, {0,11,12,14,15,16,17}}

def leftDemands : Finset Vertex := {0,2,4,5,6,7,8,9}

theorem sides : Disjoint leftSide rightSide := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem left_ok : ∀ a ∈ left, a ⊆ leftSide ∧ a.card = 5 ∧
    ∀ x ∈ leftDemands, ∃ y ∈ a, tree.Adj x y := by
  intro a ha
  simp only [left, mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxHeartbeats 1000000 in
theorem right_ok : ∀ b ∈ right, b ⊆ rightSide ∧ b.card = 7 ∧
    ∀ x : Vertex, x ∉ leftDemands → ∃ y ∈ b, tree.Adj x y := by
  intro b hb
  simp only [right, mem_insert, mem_singleton] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide +kernel

theorem multiplicity : 105 ≤ (sols tree 12).card := by
  have cnt : (left ×ˢ right).card = 105 := by rw [card_product]; decide +kernel
  rw [← cnt]
  refine card_le_card_of_injOn (fun pair => pair.1 ∪ pair.2) ?_ ?_
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb⟩ := mem_product.mp h
    obtain ⟨sa,ca,da⟩ := left_ok a ha
    obtain ⟨sb,cb,db⟩ := right_ok b hb
    refine mem_sols.mpr ⟨?_, ?_⟩
    · intro x
      by_cases hx : x ∈ leftDemands
      · obtain ⟨y,hy,hxy⟩ := da x hx
        exact ⟨y, mem_union_left _ hy, hxy⟩
      · obtain ⟨y,hy,hxy⟩ := db x hx
        exact ⟨y, mem_union_right _ hy, hxy⟩
    · rw [card_union_of_disjoint (sides.mono sa sb), ca, cb]
  · rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd h
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨hc,hd⟩ := mem_product.mp hcd
    have sa := (left_ok a ha).1
    have sb := (right_ok b hb).1
    have sc := (left_ok c hc).1
    have sd := (right_ok d hd).1
    change a ∪ b = c ∪ d at h
    have dis := disjoint_left.mp sides
    apply Prod.ext <;> dsimp <;> ext x <;>
      have hx := Finset.ext_iff.mp h x <;> rw [mem_union, mem_union] at hx <;> grind

end DoubleHub

/-- Witness for a normalized value strictly greater than one. -/
theorem example19 : ∃ m, HasStats 19 12 m ∧ 105 ≤ m := by
  open DoubleHub in
    have hm := multiplicity
    obtain ⟨D, hd⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 105) hm)
    refine ⟨_, ⟨Vertex, inferInstance, tree, acyclic, Fintype.card_fin _, by decide,
      ⟨⟨D, mem_sols.mp hd⟩, ?_⟩, rfl⟩, hm⟩
    intro E he
    exact (show packing.card = 12 by decide +kernel) ▸ pack_le packed he

end Forest
