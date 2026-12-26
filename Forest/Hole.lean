module

public import Forest.Basic

@[expose] public section

/-!
# A prescribed single uncovered vertex

On the colour class opposite to `b`, candidates are labelled by their components after
deleting all edges incident to `b`. The other colour class uses a common label.
All neighbours of a demand other than `b` have the same label. Hence we may read each
packing block from the solution assigned to its label, without splitting any such demand.
-/

noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Forest

variable {V : Type} {G : SimpleGraph V} {b : V}

/-- The neighbours of the deleted vertex lie in distinct components. -/
theorem branch_injective (hg : G.IsAcyclic) {y z : V}
    (hy : G.Adj b y) (hz : G.Adj b z)
    (he : (G.deleteIncidenceSet b).connectedComponentMk y =
          (G.deleteIncidenceSet b).connectedComponentMk z) : y = z := by
  by_contra hne
  have hsub : G.deleteIncidenceSet b ≤ G.deleteEdges {s(b, z)} :=
    deleteEdges_anti (Set.singleton_subset_iff.mpr (G.mk'_mem_incidenceSet_left_iff.mpr hz))
  have had : (G.deleteEdges {s(b, z)}).Adj b y :=
    deleteEdges_adj.mpr ⟨hy, fun h => hne (Sym2.congr_right.mp (Set.mem_singleton_iff.mp h))⟩
  exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hg hz)
    (had.reachable.trans ((ConnectedComponent.exact he).mono hsub))

def branchLabel (hg : G.IsAcyclic) (b y : V) :
    (G.deleteIncidenceSet b).ConnectedComponent :=
  (G.deleteIncidenceSet b).connectedComponentMk
    (if hg.coloringTwo y = hg.coloringTwo b then b else y)

theorem branchLabel_inj (hg : G.IsAcyclic) {y z : V}
    (hy : G.Adj b y) (hz : G.Adj b z)
    (he : branchLabel hg b y = branchLabel hg b z) : y = z := by
  apply branch_injective hg hy hz
  simpa only [branchLabel, ite_eq_right (hg.coloringTwo.valid hy.symm),
    ite_eq_right (hg.coloringTwo.valid hz.symm)] using he

theorem branchLabel_const (hg : G.IsAcyclic) {x y z : V}
    (hx : x ≠ b) (hy : G.Adj x y) (hz : G.Adj x z) :
    branchLabel hg b y = branchLabel hg b z := by
  have hcol : hg.coloringTwo y = hg.coloringTwo z := by
    have := hg.coloringTwo.valid hy
    have := hg.coloringTwo.valid hz
    omega
  by_cases h : hg.coloringTwo y = hg.coloringTwo b
  · simp only [branchLabel, ite_eq_left h, ite_eq_left (hcol.symm.trans h)]
  have hyb : y ≠ b := fun he => h (congrArg _ he)
  have h' : hg.coloringTwo z ≠ hg.coloringTwo b := fun he => h (hcol.trans he)
  have hzb : z ≠ b := fun he => h' (congrArg _ he)
  simp only [branchLabel, ite_eq_right h, ite_eq_right h']
  apply ConnectedComponent.sound
  exact (deleteIncidenceSet_adj.mpr ⟨hy.symm, hyb, hx⟩).reachable.trans
    (deleteIncidenceSet_adj.mpr ⟨hz, hx, hzb⟩).reachable

variable [Fintype V] {t : ℕ} {P : Finset V}

/-- Choose a solution for each label, avoiding its distinguished neighbour if present. -/
theorem branch_solutions (hg : G.IsAcyclic) (ht : MinSize G t) (hb : b ∈ free G t) :
    ∀ c : (G.deleteIncidenceSet b).ConnectedComponent, ∃ D : ↥(sols G t),
      ∀ y, G.Adj b y → branchLabel hg b y = c → y ∉ D.val := by
  intro c
  by_cases h : ∃ z, G.Adj b z ∧ branchLabel hg b z = c
  · obtain ⟨z, hz, he⟩ := h
    have hn : z ∉ core G t := fun mem => (mem_filter.mp hb).2 z mem hz
    have ha : ∃ D ∈ sols G t, z ∉ D := by
      by_contra! hf
      exact hn (mem_filter.mpr ⟨mem_univ _, hf⟩)
    obtain ⟨D, hD, hnot⟩ := ha
    refine ⟨⟨D, hD⟩, fun y hy he' => ?_⟩
    rw [branchLabel_inj hg hy hz (he'.trans he.symm)]
    exact hnot
  · obtain ⟨D, hd, hc⟩ := ht.1
    exact ⟨⟨D, mem_sols.mpr ⟨hd, hc⟩⟩, fun y hy he => (h ⟨y, hy, he⟩).elim⟩

/-- In a minimum solution, any choice of one neighbour for each packing vertex
recovers the entire solution. -/
theorem selected_image (hp : Pack G P) (hc : P.card = t)
    (D : ↥(sols G t)) (f : V → V) (hf : ∀ x, f x ∈ D.val ∧ G.Adj x (f x)) :
    P.image f = D.val := by
  have hi : Set.InjOn f ↑P := by
    intro x hx y hy he
    exact hp hx hy (he ▸ (hf x).2) (hf y).2
  apply eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x, _, rfl⟩ := mem_image.mp hy
    exact (hf x).1
  · rw [card_image_of_injOn hi, hc, (mem_sols.mp D.property).2]

/-- A vertex missed by the common core and outside a tight open packing can be
the unique uncovered vertex of a set of exactly the total domination number. -/
theorem single_hole {V : Type} [Fintype V] {G : SimpleGraph V} {t : ℕ} {P : Finset V} {b : V}
    (hg : G.IsAcyclic) (ht : MinSize G t) (hp : Pack G P)
    (hc : P.card = t) (hb : b ∈ free G t) (hn : b ∉ P) :
    ∃ D : Finset V, D.card = t ∧ (∀ x, x ≠ b → ∃ y ∈ D, G.Adj x y) ∧
      (∀ y ∈ D, ¬G.Adj b y) := by
  choose F hF using branch_solutions hg ht hb
  have hsel : ∀ D : ↥(sols G t), ∀ x, ∃ y ∈ D.val, G.Adj x y :=
    fun D => (mem_sols.mp D.property).1
  choose f hf using hsel
  obtain ⟨D₀, h₀, hc₀⟩ := ht.1
  let S₀ : ↥(sols G t) := ⟨D₀, mem_sols.mpr ⟨h₀, hc₀⟩⟩
  let S (x : V) := F (branchLabel hg b (f S₀ x))
  have hS (x : V) (hx : x ≠ b) (y : V) (hy : G.Adj x y) :
      S x = F (branchLabel hg b y) :=
    congrArg F (branchLabel_const hg hx (hf S₀ x).2 hy)
  let g (x : V) := f (S x) x
  have hgadj (x : V) : G.Adj x (g x) := (hf (S x) x).2
  have hi : Set.InjOn g ↑P := by
    intro x hx y hy he
    exact hp hx hy (he ▸ hgadj x) (hgadj y)
  refine ⟨P.image g, (card_image_of_injOn hi).trans hc, ?_, ?_⟩
  · intro x hx
    refine ⟨g x, ?_, hgadj x⟩
    have hmem : g x ∈ P.image (f (S x)) := by
      rw [selected_image hp hc (S x) _ (hf (S x))]
      exact (hf (S x) x).1
    obtain ⟨p, hpP, he⟩ := mem_image.mp hmem
    have had : G.Adj p (g x) := he ▸ (hf (S x) p).2
    have heq : S p = S x :=
      (hS p (fun h => hn (h ▸ hpP)) (g x) had).trans (hS x hx (g x) (hgadj x)).symm
    exact mem_image.mpr ⟨p, hpP, (congrArg (fun D => f D p) heq).trans he⟩
  · intro y hy had
    obtain ⟨p, hpP, rfl⟩ := mem_image.mp hy
    have hmem : g p ∈ (S p).val := (hf (S p) p).1
    rw [hS p (fun h => hn (h ▸ hpP)) (g p) (hgadj p)] at hmem
    exact hF _ _ had rfl hmem

end Forest
