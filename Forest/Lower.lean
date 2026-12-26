module

public import Forest.Fan
public import Forest.Packing

@[expose] public section

/-!
A thirteen-vertex tree with thirty certified choices when its terminal
vertex 3 is externally dominated. Here 3 belongs to the neighbourhood
of a forced vertex, but the fan construction only needs it outside the packing.
-/

namespace Forest
open Finset

namespace FourLeg

abbrev Vertex := Fin 13

/-- A four-legged spider. The leg ending at 3 will be attached at that leaf. -/
def parent (x : Vertex) : Vertex :=
  if x = 4 ∨ x = 7 ∨ x = 10 then 0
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

theorem two_forced (D : Finset Vertex) (hd : D ∈ sols tree 8) : 2 ∈ D := by
  obtain ⟨y, hy, ha⟩ := (mem_sols.mp hd).1 3
  have he : y = 2 := (by decide +kernel : ∀ z, tree.Adj 3 z → z = 2) y ha
  exact he ▸ hy

/-- The only neighbour of the marked leaf is compulsory before the attachment. -/
theorem forced : (2 : Vertex) ∈ core tree 8 := by
  simp only [core, mem_filter, mem_univ, true_and]
  exact two_forced

theorem marked_not_free : (3 : Vertex) ∉ free tree 8 := by
  simp only [free, mem_filter, mem_univ, true_and]
  exact fun h => h 2 forced (by decide +kernel)

def packing : Finset Vertex := {1,2,5,6,8,9,11,12}

/-- The unique packing neighbour of each candidate. -/
def owner (x : Vertex) : Vertex :=
  if x < 4 then if x = 0 ∨ x = 2 then 1 else 2
  else if x.val % 3 = 0 then x - 1 else x + 1

theorem packed : Pack tree packing := by
  have cert : ∀ x ∈ packing, ∀ z, tree.Adj x z → x = owner z := by decide +kernel
  intro x hx y hy z h₁ h₂
  exact (cert x hx z h₁).trans (cert y hy z h₂).symm

/-- Fifteen choices on the four legs. Each contains 5,8,11 and exactly one
of the two non-support vertices on each leg. At least one of 1,4,7,10
must be chosen to dominate the centre. -/
def choices : Finset (Finset Vertex) :=
  {{1,4,5,7,8,10,11}, {1,4,5,7,8,11,12}, {1,4,5,8,9,10,11},
   {1,4,5,8,9,11,12}, {1,5,6,7,8,10,11}, {1,5,6,7,8,11,12},
   {1,5,6,8,9,10,11}, {1,5,6,8,9,11,12}, {3,4,5,7,8,10,11},
   {3,4,5,7,8,11,12}, {3,4,5,8,9,10,11}, {3,4,5,8,9,11,12},
   {3,5,6,7,8,10,11}, {3,5,6,7,8,11,12}, {3,5,6,8,9,10,11}}

set_option maxHeartbeats 1000000 in
theorem valid : ∀ a ∈ choices, 0 ∉ a ∧ 2 ∉ a ∧ a.card = 7 ∧
    ∀ x : Vertex, x ≠ 1 → x ≠ 3 → ∃ y ∈ a, tree.Adj x y := by
  intro a ha
  simp only [choices, mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- The choices on the legs and the vertex dominating 1 completely
determine any set of size eight dominating all vertices except possibly 3. -/
theorem decomposition {D : Finset Vertex} (hd : D ∈ relaxed tree 8 3) :
    ∃ a ∈ choices, ∃ b ∈ ({0,2} : Finset Vertex), insert b a = D := by
  obtain ⟨cd, dom⟩ := mem_relaxed.mp hd
  have hit (i : Vertex) (hi : i ≠ 3) (s : Finset Vertex)
      (hs : ∀ y, tree.Adj i y → y ∈ s) : ∃ y ∈ D, y ∈ s := by
    obtain ⟨y, hy, ha⟩ := dom i hi
    exact ⟨y, hy, hs y ha⟩
  obtain ⟨b,hb,b'⟩ := hit 1 (by decide) {0,2} (by decide +kernel)
  obtain ⟨x,hx,x'⟩ := hit 2 (by decide) {1,3} (by decide +kernel)
  obtain ⟨y,hy,y'⟩ := hit 5 (by decide) {4,6} (by decide +kernel)
  obtain ⟨z,hz,z'⟩ := hit 8 (by decide) {7,9} (by decide +kernel)
  obtain ⟨w,hw,w'⟩ := hit 11 (by decide) {10,12} (by decide +kernel)
  have h₅ : (5 : Vertex) ∈ D := by
    simpa using hit 6 (by decide) {5} (by decide +kernel)
  have h₈ : (8 : Vertex) ∈ D := by
    simpa using hit 9 (by decide) {8} (by decide +kernel)
  have h₁₁ : (11 : Vertex) ∈ D := by
    simpa using hit 12 (by decide) {11} (by decide +kernel)
  let a : Finset Vertex := {x,y,5,z,8,w,11}
  have cert : 0 ∉ a ∧ 2 ∉ a ∧ a.card = 7 ∧ ((∃ u ∈ a, tree.Adj 0 u) → a ∈ choices) := by
    simp only [mem_insert, mem_singleton] at x' y' z' w'
    unfold a
    rcases x' with rfl | rfl <;> rcases y' with rfl | rfl <;>
      rcases z' with rfl | rfl <;> rcases w' with rfl | rfl <;> decide +kernel
  have nb : b ∉ a := by
    simp only [mem_insert, mem_singleton] at b'
    rcases b' with rfl | rfl
    · exact cert.1
    · exact cert.2.1
  have ha : insert b a = D := by
    apply eq_of_subset_of_card_le
    · simp only [a, insert_subset_iff, singleton_subset_iff]
      exact ⟨hb,hx,hy,h₅,hz,h₈,hw,h₁₁⟩
    · rw [card_insert_of_notMem nb, cert.2.2.1, cd]
  refine ⟨a, cert.2.2.2 ?_, b, b', ha⟩
  obtain ⟨u, hu, ha'⟩ := dom 0 (by decide)
  rw [← ha, mem_insert] at hu
  rcases hu with rfl | hu
  · exact False.elim ((by decide +kernel :
      ∀ t ∈ ({0,2} : Finset Vertex), ¬tree.Adj 0 t) _ b' ha')
  · exact ⟨u, hu, ha'⟩

def family (S : Finset Vertex) : Finset (Finset Vertex) :=
  (choices ×ˢ S).image fun pair => insert pair.2 pair.1

theorem family_count (S : Finset Vertex) (hs : S ⊆ {0,2}) :
    (family S).card = 15 * S.card := by
  unfold family
  rw [card_image_of_injOn, card_product, show choices.card = 15 by decide +kernel]
  rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd h
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  obtain ⟨hc,hd⟩ := mem_product.mp hcd
  obtain ⟨na,ma,_⟩ := valid a ha
  obtain ⟨nc,mc,_⟩ := valid c hc
  have hb' := hs hb
  have hd' := hs hd
  simp only [mem_insert, mem_singleton] at hb' hd'
  change insert b a = insert d c at h
  have bd : b = d := by
    have hmem : b ∈ insert d c := h ▸ mem_insert_self b a
    rw [mem_insert] at hmem
    grind
  subst d
  refine Prod.ext ?_ rfl
  ext x
  have hx := Finset.ext_iff.mp h x
  rw [mem_insert, mem_insert] at hx
  grind

theorem admissible {a : Finset Vertex} {b : Vertex} (ha : a ∈ choices)
    (hb : b ∈ ({0,2} : Finset Vertex)) : insert b a ∈ relaxed tree 8 3 := by
  obtain ⟨n₀,n₂,ca,da⟩ := valid a ha
  have nb : b ∉ a := by
    simp only [mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl <;> assumption
  refine mem_relaxed.mpr ⟨by rw [card_insert_of_notMem nb, ca], ?_⟩
  intro x hx
  by_cases h₁ : x = 1
  · subst x
    refine ⟨b, mem_insert_self .., ?_⟩
    simp only [mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl <;> decide +kernel
  · obtain ⟨y,hy,hxy⟩ := da x h₁ hx
    exact ⟨y, mem_insert_of_mem hy, hxy⟩

theorem relaxed_count : (relaxed tree 8 3).card = 30 := by
  have he : relaxed tree 8 3 = family {0,2} := by
    ext D
    constructor
    · intro hd
      obtain ⟨a,ha,b,hb,h⟩ := decomposition hd
      exact mem_image.mpr ⟨(a,b), mem_product.mpr ⟨ha,hb⟩, h⟩
    · intro hd
      obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hd
      exact admissible (mem_product.mp hab).1 (mem_product.mp hab).2
  rw [he, family_count _ (by decide)]
  decide +kernel

theorem ordinary_count : (sols tree 8).card = 15 := by
  have he : sols tree 8 = family {2} := by
    ext D
    constructor
    · intro hd
      have h₂ := two_forced D hd
      obtain ⟨a,ha,b,_,h⟩ := decomposition (sols_subset_relaxed tree 8 3 hd)
      rw [← h, mem_insert] at h₂
      have beq : b = 2 := (h₂.resolve_right (valid a ha).2.1).symm
      exact mem_image.mpr ⟨(a,b), mem_product.mpr ⟨ha, mem_singleton.mpr beq⟩, h⟩
    · intro hd
      obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hd
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      have beq : b = 2 := mem_singleton.mp hb
      subst b
      obtain ⟨hc,dom⟩ := mem_relaxed.mp (admissible (b := 2) ha (by decide))
      refine mem_sols.mpr ⟨?_,hc⟩
      intro x
      by_cases hx : x = 3
      · subst x
        exact ⟨2, mem_insert_self .., by decide +kernel⟩
      · exact dom x hx
  rw [he, family_count _ (by decide), card_singleton, mul_one]

theorem multiplicity : 30 ≤ (relaxed tree 8 3).card := relaxed_count.ge

theorem ordinary : 1 < (sols tree 8).card := ordinary_count.symm ▸ (by decide : 1 < 15)

theorem minimum : MinSize tree 8 := by
  obtain ⟨D,hd⟩ := card_pos.mp (Nat.zero_lt_one.trans ordinary)
  refine ⟨⟨D, mem_sols.mp hd⟩, fun E he => ?_⟩
  exact (show packing.card = 8 by decide +kernel) ▸ pack_le packed he

end FourLeg

/-- Every member of the lower-bound family can be taken connected. -/
theorem lower_trees (k : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W),
      H.IsTree ∧ Fintype.card W = (k+1)*13 ∧
      MinSize H ((k+1)*8) ∧ 30^k ≤ (sols H ((k+1)*8)).card := by
  open FourLeg in
    obtain ⟨W,iW,H,hg,hc,hn,ht,hm⟩ := fan_witness acyclic packed (by decide +kernel : packing.card = 8)
      (by decide +kernel : (3 : Vertex) ∉ packing) ordinary k
    rw [relaxed_count] at hm
    exact ⟨W,iW,H,⟨hc connected,hg⟩,by simpa [Vertex] using hn,ht,hm⟩

/-- At fixed ratio of order to domination number 13/8, each additional
copy contributes at least thirty independent choices. -/
theorem lower_family (k : ℕ) : ∃ j, 30^k ≤ j ∧ HasStats ((k+1)*13) ((k+1)*8) j := by
  obtain ⟨W,iW,H,hg,hn,ht,hm⟩ := lower_trees k
  exact ⟨_, hm, W, iW, H, hg.2, hn, Nat.mul_pos (Nat.succ_pos k) (by decide), ht, rfl⟩

end Forest
