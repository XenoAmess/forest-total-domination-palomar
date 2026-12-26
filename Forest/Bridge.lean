module

public import Forest.Basic
public import Mathlib.Data.Finset.Sum

@[expose] public section

/-!
# Joining two copies of a forest

The two endpoints are outside a tight open packing. Thus all the old packing
constraints survive the extra edge. A set which missed exactly the second
endpoint now contributes a new solution.
-/

noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Forest

namespace Glue
variable {V W : Type} {G : SimpleGraph V} {J : SimpleGraph W} {a : V} {b : W}

/-- Disjoint union on a sum type. -/
def copies (G : SimpleGraph V) (J : SimpleGraph W) : SimpleGraph (V ⊕ W) where
  Adj
    | .inl x, .inl y => G.Adj x y
    | .inr x, .inr y => J.Adj x y
    | _, _ => False
  symm := ⟨by rintro (x | x) (y | y) h <;> first | exact h.symm | exact h⟩
  loopless := ⟨by
    rintro (x | x) h
    · exact G.loopless.irrefl _ h
    · exact J.loopless.irrefl _ h⟩

/-- A walk that starts in the range of a map closed under adjacency lifts to the source. -/
lemma lift_reach {H : SimpleGraph W} {f : V → W} {x : V} {y : W}
    (step : ∀ u v, H.Adj (f u) v → ∃ w, v = f w ∧ G.Adj u w)
    (hr : H.Reachable (f x) y) : ∃ z, y = f z ∧ G.Reachable x z := by
  rw [reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact ⟨_, rfl, .rfl⟩
  | tail _ h ih =>
    obtain ⟨u, rfl, hu⟩ := ih
    obtain ⟨w, hw, h'⟩ := step u _ h
    exact ⟨w, hw, hu.trans h'.reachable⟩

lemma copies_separate (G : SimpleGraph V) (J : SimpleGraph W) (a : V) (b : W) :
    ¬ (copies G J).Reachable (.inl a) (.inr b) := by
  intro h
  obtain ⟨_, he, _⟩ := lift_reach (G := G) (f := Sum.inl) (by
    rintro u (v | v) hv
    · exact ⟨v, rfl, hv⟩
    · contradiction) h
  contradiction

lemma copies_acyclic (hg : G.IsAcyclic) (hj : J.IsAcyclic) : (copies G J).IsAcyclic := by
  refine isAcyclic_iff_forall_adj_isBridge.mpr ?_
  rintro (x | x) (y | y) hxy <;> try contradiction
  · apply isBridge_iff.mpr
    intro hr
    obtain ⟨z, he, hz⟩ := lift_reach (G := G.deleteEdges {s(x,y)}) (f := Sum.inl) (by
      rintro u (v | v) hv
      · exact ⟨v, rfl, by simpa [deleteEdges_adj, copies, Sym2.eq_iff] using hv⟩
      · simp [deleteEdges_adj, copies] at hv) hr
    obtain rfl := Sum.inl.inj he
    exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hg hxy) hz
  · apply isBridge_iff.mpr
    intro hr
    obtain ⟨z, he, hz⟩ := lift_reach (G := J.deleteEdges {s(x,y)}) (f := Sum.inr) (by
      rintro u (v | v) hv
      · simp [deleteEdges_adj, copies] at hv
      · exact ⟨v, rfl, by simpa [deleteEdges_adj, copies, Sym2.eq_iff] using hv⟩) hr
    obtain rfl := Sum.inr.inj he
    exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hj hxy) hz

/-- Add a single edge between the prescribed vertices in the disjoint union. -/
def joined (G : SimpleGraph V) (J : SimpleGraph W) (a : V) (b : W) :=
  copies G J ⊔ edge (.inl a) (.inr b)

theorem joined_acyclic (hg : G.IsAcyclic) (hj : J.IsAcyclic) (a : V) (b : W) :
    (joined G J a b).IsAcyclic :=
  (copies_acyclic hg hj).sup_edge_of_not_reachable (copies_separate G J a b)

lemma joined_connected (a : V) (b : W) (hg : G.Connected) (hj : J.Connected) :
    (joined G J a b).Connected := by
  let left : G →g joined G J a b := ⟨Sum.inl, fun {_ _} h => (sup_adj ..).mpr (.inl h)⟩
  let right : J →g joined G J a b := ⟨Sum.inr, fun {_ _} h => (sup_adj ..).mpr (.inl h)⟩
  have cross : (joined G J a b).Adj (.inl a) (.inr b) := by simp [joined, edge_adj]
  refine (connected_iff_exists_forall_reachable _).mpr ⟨.inl a, ?_⟩
  rintro (x | x)
  · exact (hg a x).map left
  · exact cross.reachable.trans ((hj b x).map right)

lemma joined_pack {P : Finset V} {Q : Finset W} (hp : Pack G P) (hq : Pack J Q)
    (ha : a ∉ P) (hb : b ∉ Q) :
    Pack (joined G J a b) (P.disjSum Q) := by
  have old {x z} (hx : x ∈ P.disjSum Q) (hxz : (joined G J a b).Adj x z) :
      (copies G J).Adj x z := by
    rcases (sup_adj ..).mp hxz with h | h
    · exact h
    rcases ((edge_adj ..).mp h).1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact (ha (inl_mem_disjSum.mp hx)).elim
    · exact (hb (inr_mem_disjSum.mp hx)).elim
  intro x hx y hy z hxz hyz
  have h₁ := old hx hxz
  have h₂ := old hy hyz
  cases x <;> cases y <;> cases z <;> simp [copies] at h₁ h₂ hx hy ⊢
  · exact hp hx hy h₁ h₂
  · exact hq hx hy h₁ h₂

lemma packing_bound {P D : Finset V} (hp : Pack G P) (hd : Dom G D) :
    P.card ≤ D.card := by
  choose f hf hadj using hd
  apply card_le_card_of_injOn f
  · exact fun x _ => hf x
  · intro x hx y hy he
    exact hp hx hy (hadj x) (he.symm ▸ hadj y : G.Adj y (f x))

variable [Fintype V] {t : ℕ}

lemma joined_solutions (a b : V) {D E : Finset V}
    (hD : D ∈ sols G t) (hE : E ∈ sols G t) :
    D.disjSum E ∈ sols (joined G G a b) (2 * t) := by
  obtain ⟨hd, cd⟩ := mem_sols.mp hD
  obtain ⟨he, ce⟩ := mem_sols.mp hE
  refine mem_sols.mpr ⟨?_, by rw [card_disjSum, cd, ce, two_mul]⟩
  rintro (x | x)
  · obtain ⟨y, hy, hxy⟩ := hd x
    exact ⟨.inl y, inl_mem_disjSum.mpr hy, (sup_adj ..).mpr (.inl hxy)⟩
  · obtain ⟨y, hy, hxy⟩ := he x
    exact ⟨.inr y, inr_mem_disjSum.mpr hy, (sup_adj ..).mpr (.inl hxy)⟩

lemma joined_extra [Fintype W] {u : ℕ} {D : Finset V} {E : Finset W}
    (hD : D ∈ sols G t) (ha : a ∈ D)
    (ce : E.card = u) (he : ∀ x, x ≠ b → ∃ y ∈ E, J.Adj x y) :
    D.disjSum E ∈ sols (joined G J a b) (t + u) := by
  obtain ⟨hd, cd⟩ := mem_sols.mp hD
  refine mem_sols.mpr ⟨?_, by rw [card_disjSum, cd, ce]⟩
  rintro (x | x)
  · obtain ⟨y, hy, hxy⟩ := hd x
    exact ⟨.inl y, inl_mem_disjSum.mpr hy, (sup_adj ..).mpr (.inl hxy)⟩
  · by_cases h : x = b
    · exact ⟨.inl a, inl_mem_disjSum.mpr ha, by simp [joined, edge_adj, h]⟩
    · obtain ⟨y, hy, hxy⟩ := he x h
      exact ⟨.inr y, inr_mem_disjSum.mpr hy, (sup_adj ..).mpr (.inl hxy)⟩

lemma outside_solution {P : Finset V} (hc : P.card = t) (hm : 1 < (sols G t).card) :
    ∃ D ∈ sols G t, ∃ a ∈ D, a ∉ P := by
  by_contra! hall
  have eqP (D) (hD : D ∈ sols G t) : D = P :=
    eq_of_subset_of_card_le (fun x hx => hall D hD x hx) (by rw [hc, (mem_sols.mp hD).2])
  exact hm.not_ge (card_le_one.mpr fun D hD E hE => (eqP D hD).trans (eqP E hE).symm)

end Glue
open Glue
variable {V : Type} [Fintype V] {G : SimpleGraph V} {t : ℕ} {b : V}

/-- The new forest is connected whenever the original forest is connected. -/
theorem bridge_witness {P : Finset V} (hg : G.IsAcyclic)
    (hp : Pack G P) (hc : P.card = t) (hn : b ∉ P)
    (hh : ∃ D : Finset V, D.card = t ∧ (∀ x, x ≠ b → ∃ y ∈ D, G.Adj x y) ∧
      (∀ y ∈ D, ¬G.Adj b y))
    (hm : 1 < (sols G t).card) :
    ∃ a ∉ P, ∃ H : SimpleGraph (V ⊕ V), H = joined G G a b ∧
      H.IsAcyclic ∧ (G.Connected → H.Connected) ∧
      MinSize H (2 * t) ∧ (sols G t).card ^ 2 < (sols H (2 * t)).card := by
  obtain ⟨D, hD, a, ha, hap⟩ := outside_solution hc hm
  obtain ⟨E, ce, he, miss⟩ := hh
  have extra := joined_extra hD ha ce he
  rw [← two_mul] at extra
  let H := joined G G a b
  refine ⟨a, hap, H, rfl, joined_acyclic hg hg a b, fun h => joined_connected a b h h,
    ⟨⟨_, mem_sols.mp extra⟩, ?_⟩, ?_⟩
  · intro F hF
    have bound := packing_bound (joined_pack hp hp hap hn) hF
    rwa [card_disjSum, hc, ← two_mul] at bound
  · let old := ((sols G t) ×ˢ (sols G t)).map Finset.sumEquiv.symm.toEmbedding
    have sub : old ⊆ sols H (2 * t) := by
      intro F hF
      obtain ⟨⟨A, B⟩, hab, rfl⟩ := mem_map.mp hF
      exact joined_solutions a b (mem_product.mp hab).1 (mem_product.mp hab).2
    have no : D.disjSum E ∉ old := by
      intro h
      obtain ⟨⟨A, B⟩, hab, eq⟩ := mem_map.mp h
      have be : B = E := (disjSum_inj.mp eq).2
      subst B
      obtain ⟨y, hy, adj⟩ := (mem_sols.mp (mem_product.mp hab).2).1 b
      exact miss y hy adj
    have lt := card_lt_card (show old ⊂ sols H (2 * t) from ⟨sub, fun h => no (h extra)⟩)
    simpa [old, pow_two] using lt

/-- Connecting two copies by one edge strictly increases the product count without
changing either the vertex count or the domination number of the disjoint union. -/
theorem bridge {P : Finset V} (hg : G.IsAcyclic) (ht0 : 0 < t)
    (hp : Pack G P) (hc : P.card = t) (hn : b ∉ P)
    (hh : ∃ D : Finset V, D.card = t ∧ (∀ x, x ≠ b → ∃ y ∈ D, G.Adj x y) ∧
      (∀ y ∈ D, ¬G.Adj b y))
    (hm : 1 < (sols G t).card) :
    ∃ m', (sols G t).card ^ 2 < m' ∧ HasStats (2 * Fintype.card V) (2 * t) m' := by
  obtain ⟨_, _, H, _, hH, _, hmin, hlt⟩ := bridge_witness hg hp hc hn hh hm
  exact ⟨_, hlt, V ⊕ V, inferInstance, H, hH, by rw [Fintype.card_sum, two_mul],
    by omega, hmin, rfl⟩

end Forest
