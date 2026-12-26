module

public import Forest.Basic

@[expose] public section

/-!
An elimination proof of the open packing theorem for forests.  For any
subset of the demands, one may cover a demand with a single candidate
that also covers every other demand with an overlapping neighbourhood.
-/

open Finset
open scoped Classical

namespace Forest
variable {V : Type} {G : SimpleGraph V}

/-- An open packing injects into any total dominating set. -/
theorem pack_le {P D : Finset V} (hp : Pack G P) (hd : Dom G D) :
    P.card ≤ D.card := by
  choose f hf ha using hd
  exact card_le_card_of_injOn f (fun x _ => hf x)
    (fun x hx y hy h => hp hx hy (ha x) (h.symm ▸ ha y))

variable [Fintype V]

/-- Every nonempty induced subforest has a vertex with at most one neighbour. -/
theorem exists_sparse (hg : G.IsAcyclic) (U : Finset V) (hu : U.Nonempty) :
    ∃ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, G.Adj x y → G.Adj x z → y = z := by
  let H := G.induce (U : Set V)
  let _ : Nonempty ↥(U : Set V) := ⟨⟨hu.choose, hu.choose_spec⟩⟩
  have hH : H.IsAcyclic := hg.induce _
  have hsmall : ∃ x, H.degree x ≤ 1 := by
    by_contra! h
    have he := hH.ncard_edgeSet_add_one_le_card
    rw [Set.ncard_eq_toFinset_card', Nat.card_eq_fintype_card] at he
    change H.edgeFinset.card + 1 ≤ _ at he
    have hd : ∑ _x : ↥(U : Set V), 2 ≤ ∑ x, H.degree x :=
      sum_le_sum fun x _ => h x
    rw [sum_const, card_univ, smul_eq_mul, H.sum_degrees_eq_twice_card_edges] at hd
    omega
  obtain ⟨x, hx⟩ := hsmall
  refine ⟨x.val, x.property, ?_⟩
  intro y hy z hz hxy hxz
  by_contra hne
  apply (not_lt_of_ge hx)
  rw [← H.card_neighborFinset_eq_degree]
  exact one_lt_card.mpr ⟨⟨y, hy⟩, (H.mem_neighborFinset _ _).mpr hxy,
    ⟨z, hz⟩, (H.mem_neighborFinset _ _).mpr hxz, fun he => hne (congrArg Subtype.val he)⟩

/-- The greedy step. If a candidate sees two demands, call it shared.
Apply the sparse-vertex lemma to the union of demands and shared candidates.
A shared candidate cannot be sparse there. -/
theorem pivot (hg : G.IsAcyclic) (hne : ∀ x, ∃ y, G.Adj x y)
    (S : Finset V) (hs : S.Nonempty) :
    ∃ x ∈ S, ∃ y, G.Adj x y ∧
      ∀ u ∈ S, ∀ z, G.Adj x z → G.Adj u z → G.Adj u y := by
  let B : Finset V := univ.filter fun z =>
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ G.Adj x z ∧ G.Adj y z
  have hsU : S ⊆ S ∪ B := subset_union_left
  have hbU : B ⊆ S ∪ B := subset_union_right
  obtain ⟨x, hx, hx'⟩ := exists_sparse hg (S ∪ B) (hs.mono hsU)
  have hxs : x ∈ S := by
    rcases mem_union.mp hx with h | h
    · exact h
    · obtain ⟨u, hu, v, hv, huv, hux, hvx⟩ := (mem_filter.mp h).2
      exact False.elim (huv (hx' u (hsU hu) v (hsU hv) hux.symm hvx.symm))
  have hay : ∃ y, G.Adj x y ∧ ∀ z ∈ B, G.Adj x z → z = y := by
    by_cases h : ∃ y ∈ B, G.Adj x y
    · obtain ⟨y, hy, hxy⟩ := h
      exact ⟨y, hxy, fun z hz hxz => hx' z (hbU hz) y (hbU hy) hxz hxy⟩
    · obtain ⟨y, hxy⟩ := hne x
      exact ⟨y, hxy, fun z hz hxz => False.elim (h ⟨z, hz, hxz⟩)⟩
  obtain ⟨y, hxy, hy⟩ := hay
  refine ⟨x, hxs, y, hxy, ?_⟩
  intro u hu z hxz huz
  by_cases he : x = u
  · exact he ▸ hxy
  · have hzb : z ∈ B := mem_filter.mpr ⟨mem_univ _, x, hxs, u, hu, he, hxz, huz⟩
    exact hy z hzb hxz ▸ huz

/-- For a prescribed subset of demands, produce a packing of these demands
and a cover no larger than the packing. -/
theorem pack_cover (hg : G.IsAcyclic) (hne : ∀ x, ∃ y, G.Adj x y)
    (S : Finset V) :
    ∃ P D : Finset V, P ⊆ S ∧ Pack G P ∧ D.card ≤ P.card ∧
      ∀ x ∈ S, ∃ y ∈ D, G.Adj x y := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h | hs
    · subst S
      exact ⟨∅, ∅, Subset.rfl, by simp [Pack], le_rfl, by simp⟩
    obtain ⟨x, hx, y, hxy, hpiv⟩ := pivot hg hne S hs
    let R := S.filter fun u => ¬ G.Adj u y
    have hrs : R ⊆ S := filter_subset _ _
    have hxr : x ∉ R := fun h => (mem_filter.mp h).2 hxy
    obtain ⟨P, D, hpr, hp, hd, hcov⟩ := ih R ⟨hrs, fun h => hxr (h hx)⟩
    have hxp : x ∉ P := fun h => hxr (hpr h)
    have sep : ∀ u ∈ P, ∀ z, G.Adj x z → G.Adj u z → False :=
      fun u hu z hxz huz =>
        (mem_filter.mp (hpr hu)).2 (hpiv u (hrs (hpr hu)) z hxz huz)
    refine ⟨insert x P, insert y D, insert_subset hx (hpr.trans hrs), ?_, ?_, ?_⟩
    · intro u hu v hv z huz hvz
      rcases mem_insert.mp hu with rfl | hpu <;> rcases mem_insert.mp hv with rfl | hpv
      · rfl
      · exact False.elim (sep _ hpv _ huz hvz)
      · exact False.elim (sep _ hpu _ hvz huz)
      · exact hp hpu hpv huz hvz
    · rw [card_insert_of_notMem hxp]
      exact (card_insert_le _ _).trans (Nat.add_le_add_right hd 1)
    · intro u hu
      by_cases huy : G.Adj u y
      · exact ⟨y, mem_insert_self _ _, huy⟩
      · obtain ⟨v, hv, huv⟩ := hcov u (mem_filter.mpr ⟨hu, huy⟩)
        exact ⟨v, mem_insert_of_mem hv, huv⟩

/-- Rall's equality in the form used for counting. -/
theorem exists_pack {t : ℕ} (hg : G.IsAcyclic) (ht : MinSize G t) :
    ∃ P : Finset V, Pack G P ∧ P.card = t := by
  obtain ⟨⟨D, hd, hdt⟩, hmin⟩ := ht
  have hne : ∀ x, ∃ y, G.Adj x y := by
    intro x
    obtain ⟨y, _, hxy⟩ := hd x
    exact ⟨y, hxy⟩
  obtain ⟨P, C, _, hp, hcp, hcov⟩ := pack_cover hg hne univ
  have hc : Dom G C := fun x => hcov x (mem_univ x)
  exact ⟨P, hp, le_antisymm ((pack_le hp hd).trans_eq hdt) ((hmin C hc).trans hcp)⟩

end Forest
