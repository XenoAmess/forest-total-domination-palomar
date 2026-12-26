module

public import Forest.Basic

@[expose] public section

/-!
A surplus of variable blocks forces a free vertex outside the packing.
We use the degree sum in an induced forest, with the edges from H to Z
counted at both ends.
-/

noncomputable section
open Finset
open scoped Classical

namespace Forest

variable {V : Type} [Fintype V] {G : SimpleGraph V} {P : Finset V} {t : ℕ}

theorem forest_degree_sum_gap (hg : G.IsAcyclic) (S : Finset V) (hs : S.Nonempty) :
    (∑ x ∈ S, (S.filter (G.Adj x)).card) + 2 ≤ 2 * S.card := by
  let T := G.induce (S : Set V)
  have : Nonempty (S : Set V) := by
    obtain ⟨x, hx⟩ := hs
    exact ⟨⟨x, hx⟩⟩
  have he : T.edgeSet.ncard + 1 ≤ Nat.card (S : Set V) :=
    (hg.induce (S : Set V)).ncard_edgeSet_add_one_le_card
  have he' : T.edgeFinset.card + 1 ≤ S.card := by
    rw [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard]
    simpa only [Nat.card_coe_set_eq, Set.ncard_coe_finset] using he
  have hd (x : (S : Set V)) : (S.filter (G.Adj x)).card = T.degree x := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    symm
    apply card_bij (fun y _ => y.val)
    · intro y hy
      exact mem_filter.mpr ⟨y.property, (T.mem_neighborFinset x y).mp hy⟩
    · exact fun _ _ _ _ h => Subtype.ext h
    · intro y hy
      obtain ⟨hys, hxy⟩ := mem_filter.mp hy
      exact ⟨⟨y, hys⟩, (T.mem_neighborFinset x _).mpr hxy, rfl⟩
  rw [← sum_finset_coe (fun x => (S.filter (G.Adj x)).card) S]
  simp_rw [hd]
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges]
  omega

theorem forest_degree_sum (hg : G.IsAcyclic) (S : Finset V) (hs : S.Nonempty) :
    (∑ x ∈ S, (S.filter (G.Adj x)).card) < 2 * S.card := by
  have := forest_degree_sum_gap hg S hs
  omega

omit [Fintype V] in
theorem adj_sum_swap (G : SimpleGraph V) (H Z : Finset V) :
    (∑ z ∈ Z, (H.filter (G.Adj z)).card) = ∑ y ∈ H, (Z.filter (G.Adj y)).card := by
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  simp only [G.adj_comm z y]

omit [Fintype V] in
theorem choose_neighbours {A B : Finset V} (hp : Pack G P) (ha : A ⊆ P)
    (h : ∀ x ∈ A, ∃ y ∈ B, G.Adj x y) : A.card ≤ B.card := by
  have ex (x : A) : ∃ y : B, G.Adj x y := by
    obtain ⟨y, hy, hxy⟩ := h x x.property
    exact ⟨⟨y, hy⟩, hxy⟩
  choose f hf using ex
  apply card_le_card_of_injective (f := f)
  intro x y eq
  exact Subtype.ext (hp (ha x.property) (ha y.property) (hf x) (eq.symm ▸ hf y : G.Adj y (f x)))

theorem free_no_core {x y : V} (hx : x ∈ free G t) (hy : y ∈ core G t) :
    ¬ G.Adj x y :=
  (mem_filter.mp hx).2 y hy

theorem not_free_core {x : V} (hx : x ∉ free G t) :
    ∃ y ∈ core G t, G.Adj x y := by
  simpa [free] using hx

theorem free_two_neighbours (ht : MinSize G t) {x : V} (hx : x ∈ free G t) :
    ∃ a b, G.Adj x a ∧ G.Adj x b ∧ a ≠ b := by
  obtain ⟨D, hd, _⟩ := ht.1
  obtain ⟨a, _, ha⟩ := hd x
  have hn : a ∉ core G t := fun h => free_no_core hx h ha
  have ex : ∃ D ∈ sols G t, a ∉ D := by simpa [core, and_assoc] using hn
  obtain ⟨E, he, hae⟩ := ex
  obtain ⟨b, hb, hxb⟩ := (mem_sols.mp he).1 x
  exact ⟨a, b, ha, hxb, fun e => hae (e.symm ▸ hb)⟩

/-- On the induced forest W ∪ H ∪ Z, all W-vertices and H-vertices have degree at
least two. The Z-vertices have total degree at least |Z| + |H|. -/
theorem compare_outer_sets (hg : G.IsAcyclic) (W H Z : Finset V)
    (dwh : Disjoint W H) (dwz : Disjoint W Z) (dhz : Disjoint H Z)
    (hw : ∀ x ∈ W, ∃ a ∈ W ∪ H, ∃ b ∈ W ∪ H, G.Adj x a ∧ G.Adj x b ∧ a ≠ b)
    (hh : ∀ y ∈ H, (∃ x ∈ W, G.Adj y x) ∧ ∃ z ∈ Z, G.Adj y z)
    (hz : ∀ z ∈ Z, ∃ q ∈ Z, G.Adj z q)
    (hwne : W.Nonempty) : H.card < Z.card := by
  let S := W ∪ H ∪ Z
  let d := fun x => (S.filter (G.Adj x)).card
  have hs : S.Nonempty := (hwne.mono (subset_union_left.trans subset_union_left))
  have hd : (∑ x ∈ S, d x) < 2 * S.card := forest_degree_sum hg S hs
  have dh : Disjoint (W ∪ H) Z := disjoint_union_left.mpr ⟨dwz, dhz⟩
  dsimp only [S] at hd
  rw [sum_union dh, sum_union dwh, card_union_of_disjoint dh, card_union_of_disjoint dwh] at hd
  have lw : W.card * 2 ≤ ∑ x ∈ W, d x := by
    calc
      _ = ∑ _ ∈ W, (2 : ℕ) := by simp
      _ ≤ _ := sum_le_sum fun x hx => by
        obtain ⟨a, ha, b, hb, hxa, hxb, hab⟩ := hw x hx
        exact one_lt_card.mpr ⟨a, mem_filter.mpr ⟨mem_union_left _ ha, hxa⟩,
          b, mem_filter.mpr ⟨mem_union_left _ hb, hxb⟩, hab⟩
  have lh : H.card * 2 ≤ ∑ y ∈ H, d y := by
    calc
      _ = ∑ _ ∈ H, (2 : ℕ) := by simp
      _ ≤ _ := sum_le_sum fun y hy => by
        obtain ⟨⟨x, hx, hyx⟩, z, hz', hyz⟩ := hh y hy
        exact one_lt_card.mpr ⟨x, mem_filter.mpr ⟨mem_union_left _ (mem_union_left _ hx), hyx⟩,
          z, mem_filter.mpr ⟨mem_union_right _ hz', hyz⟩,
          fun e => disjoint_left.mp dwz hx (e.symm ▸ hz')⟩
  have lzh : H.card ≤ ∑ z ∈ Z, (H.filter (G.Adj z)).card := by
    rw [adj_sum_swap]
    calc
      _ = ∑ _ ∈ H, (1 : ℕ) := by simp
      _ ≤ _ := sum_le_sum fun y hy => by
        obtain ⟨z, hz', hyz⟩ := (hh y hy).2
        exact card_pos.mpr ⟨z, mem_filter.mpr ⟨hz', hyz⟩⟩
  have lz : Z.card + H.card ≤ ∑ z ∈ Z, d z := by
    calc
      _ ≤ (∑ _ ∈ Z, (1 : ℕ)) + ∑ z ∈ Z, (H.filter (G.Adj z)).card := by simpa
      _ = ∑ z ∈ Z, (1 + (H.filter (G.Adj z)).card) := (sum_add_distrib).symm
      _ ≤ _ := sum_le_sum fun z hz' => by
        obtain ⟨q, hq, hzq⟩ := hz z hz'
        have hq' : q ∉ H.filter (G.Adj z) := fun h =>
          disjoint_left.mp dhz (mem_filter.mp h).1 hq
        rw [add_comm, ← card_insert_of_notMem hq']
        apply card_le_card
        intro u hu
        rcases mem_insert.mp hu with h | h
        · subst u
          exact mem_filter.mpr ⟨mem_union_right _ hq, hzq⟩
        · obtain ⟨huh, hzu⟩ := mem_filter.mp h
          exact mem_filter.mpr ⟨mem_union_left _ (mem_union_right _ huh), hzu⟩
  omega

/-- The core and the representatives of the free packing blocks are disjoint
subsets of any minimum total dominating set. -/
theorem core_add_free_le (ht : MinSize G t) (hp : Pack G P) :
    (core G t).card + (P ∩ free G t).card ≤ t := by
  obtain ⟨D, hd, htd⟩ := ht.1
  have hcd : core G t ⊆ D := fun _ h => (mem_filter.mp h).2 _ (mem_sols.mpr ⟨hd, htd⟩)
  have hfd : (P ∩ free G t).card ≤ (D \ core G t).card := by
    refine choose_neighbours hp inter_subset_left fun x hx => ?_
    obtain ⟨y, hy, hxy⟩ := hd x
    exact ⟨y, mem_sdiff.mpr ⟨hy, fun h => free_no_core (mem_inter.mp hx).2 h hxy⟩, hxy⟩
  have hcard := card_sdiff_add_card_eq_card hcd
  omega

/-- More than half of the packing blocks are free only if a free vertex exists
outside the packing. -/
theorem outside (hg : G.IsAcyclic) (ht : MinSize G t) (hp : Pack G P) (_hc : P.card = t)
    (hr : t < 2 * (P ∩ free G t).card) : ∃ b ∈ free G t, b ∉ P := by
  by_contra! hsub
  have hfp : free G t ⊆ P := fun x hx => hsub x hx
  have hcf := core_add_free_le ht hp
  rw [inter_eq_right.mpr hfp] at hr hcf
  let W := free G t \ core G t
  let Z := core G t \ free G t
  let H := univ.filter fun y => y ∉ W ∧ ∃ x ∈ W, G.Adj x y
  have hsize : Z.card < W.card := by
    apply card_sdiff_lt_card_sdiff_iff.mpr
    omega
  have hwp : W ⊆ P := fun _ h => hfp (mem_sdiff.mp h).1
  have hnc {x y : V} (hx : x ∈ W) (hxy : G.Adj x y) : y ∉ core G t :=
    fun h => free_no_core (mem_sdiff.mp hx).1 h hxy
  have dwh : Disjoint W H := disjoint_left.mpr fun _ hx hy => (mem_filter.mp hy).2.1 hx
  have dwz : Disjoint W Z :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  have dhz : Disjoint H Z := by
    apply disjoint_left.mpr
    intro y hy hz
    obtain ⟨x, hx, hxy⟩ := (mem_filter.mp hy).2.2
    exact hnc hx hxy (mem_sdiff.mp hz).1
  have hwh {x y : V} (hx : x ∈ W) (hxy : G.Adj x y) : y ∈ W ∪ H := by
    by_cases hy : y ∈ W
    · exact mem_union_left _ hy
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hy, x, hx, hxy⟩)
  have hle : W.card ≤ H.card := by
    refine choose_neighbours hp hwp fun x hx => ?_
    obtain ⟨a, b, ha, hb, hab⟩ := free_two_neighbours ht (mem_sdiff.mp hx).1
    rcases mem_union.mp (hwh hx ha) with haw | hah
    · rcases mem_union.mp (hwh hx hb) with hbw | hbh
      · exact (hab (hp (hwp haw) (hwp hbw) ha.symm hb.symm)).elim
      · exact ⟨b, hbh, hb⟩
    · exact ⟨a, hah, ha⟩
  have hlt : H.card < Z.card := by
    refine compare_outer_sets hg W H Z dwh dwz dhz ?_ ?_ ?_ (card_pos.mp (by omega))
    · intro x hx
      obtain ⟨a, b, ha, hb, hab⟩ := free_two_neighbours ht (mem_sdiff.mp hx).1
      exact ⟨a, hwh hx ha, b, hwh hx hb, ha, hb, hab⟩
    · intro y hy
      obtain ⟨hnw, x, hx, hxy⟩ := (mem_filter.mp hy).2
      have hnf : y ∉ free G t := fun h => hnw (mem_sdiff.mpr ⟨h, hnc hx hxy⟩)
      obtain ⟨z, hz, hyz⟩ := not_free_core hnf
      have hnz : z ∉ free G t := fun h =>
        (mem_sdiff.mp hx).2 ((hp (hwp hx) (hfp h) hxy hyz.symm).symm ▸ hz)
      exact ⟨⟨x, hx, hxy.symm⟩, z, mem_sdiff.mpr ⟨hz, hnz⟩, hyz⟩
    · intro z hz
      obtain ⟨q, hq, hzq⟩ := not_free_core (mem_sdiff.mp hz).2
      exact ⟨q, mem_sdiff.mpr ⟨hq, fun h => free_no_core h (mem_sdiff.mp hz).1 hzq.symm⟩, hzq⟩
  omega

end Forest
