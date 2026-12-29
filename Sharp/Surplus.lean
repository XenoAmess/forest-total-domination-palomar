module

public import Sharp.Defs

@[expose] public section

/-!
If a set containing all forced vertices leaves more packing blocks uncovered
than its size, there are exceptions outside the packing. Adding neighbours of
all those exceptions quantifies their number and gives a low-degree witness.
-/

noncomputable section
open Finset
open scoped Classical
namespace Forest.Sharp

variable {V : Type} [Fintype V] {G : SimpleGraph V} {P C : Finset V} {t : ℕ}

-- These local degree and injection arguments follow Forest.EdgeCount.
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

/-- The degree argument for the common core also works for every superset. -/
theorem inside_bound (hg : G.IsAcyclic) (ht : MinSize G t)
    (hp : Pack G P) (hc : core G t ⊆ C)
    (hfp : uncovered G univ C ⊆ P) : (uncovered G univ C).card ≤ C.card := by
  let U := uncovered G univ C
  have no_adj {x y : V} (hx : x ∈ U) (hy : y ∈ C) : ¬ G.Adj x y :=
    (mem_filter.mp hx).2 y hy
  have has_adj {x : V} (hx : x ∉ U) : ∃ y ∈ C, G.Adj x y := by
    simpa [U, uncovered] using hx
  have is_free {x : V} (hx : x ∈ U) : x ∈ free G t :=
    mem_filter.mpr ⟨mem_univ _, fun _ hy => no_adj hx (hc hy)⟩
  by_contra! h
  let W := U \ C
  let Z := C \ U
  let H := univ.filter fun y => y ∉ W ∧ ∃ x ∈ W, G.Adj x y
  have hsize : Z.card < W.card := card_sdiff_lt_card_sdiff_iff.mpr h
  have hwp : W ⊆ P := fun _ h => hfp (mem_sdiff.mp h).1
  have hnc {x y : V} (hx : x ∈ W) (hxy : G.Adj x y) : y ∉ C :=
    fun h => no_adj (mem_sdiff.mp hx).1 h hxy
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
    obtain ⟨a, b, ha, hb, hab⟩ := free_two_neighbours ht (is_free (mem_sdiff.mp hx).1)
    rcases mem_union.mp (hwh hx ha) with haw | hah
    · rcases mem_union.mp (hwh hx hb) with hbw | hbh
      · exact (hab (hp (hwp haw) (hwp hbw) ha.symm hb.symm)).elim
      · exact ⟨b, hbh, hb⟩
    · exact ⟨a, hah, ha⟩
  have hlt : H.card < Z.card := by
    refine compare_outer_sets hg W H Z dwh dwz dhz ?_ ?_ ?_ (card_pos.mp (by omega))
    · intro x hx
      obtain ⟨a, b, ha, hb, hab⟩ := free_two_neighbours ht (is_free (mem_sdiff.mp hx).1)
      exact ⟨a, hwh hx ha, b, hwh hx hb, ha, hb, hab⟩
    · intro y hy
      obtain ⟨hnw, x, hx, hxy⟩ := (mem_filter.mp hy).2
      have hnf : y ∉ U := fun h => hnw (mem_sdiff.mpr ⟨h, hnc hx hxy⟩)
      obtain ⟨z, hz, hyz⟩ := has_adj hnf
      have hnz : z ∉ U := fun h =>
        (mem_sdiff.mp hx).2 ((hp (hwp hx) (hfp h) hxy hyz.symm).symm ▸ hz)
      exact ⟨⟨x, hx, hxy.symm⟩, z, mem_sdiff.mpr ⟨hz, hnz⟩, hyz⟩
    · intro z hz
      obtain ⟨q, hq, hzq⟩ := has_adj (mem_sdiff.mp hz).2
      exact ⟨q, mem_sdiff.mpr ⟨hq, fun h => no_adj h (mem_sdiff.mp hz).1 hzq.symm⟩, hzq⟩
  omega

/-- Adjoining |E| vertices covers every exception outside P and costs at most
|E| formerly uncovered blocks of P. -/
theorem exception_count (hg : G.IsAcyclic) (ht : MinSize G t)
    (hp : Pack G P) (hc : core G t ⊆ C) :
    (uncovered G P C).card ≤ C.card + 2 * (uncovered G univ C \ P).card := by
  let E := uncovered G univ C \ P
  obtain ⟨D, hD, _⟩ := ht.1
  choose f _ hf using hD
  let T := E.image f
  have hT : T.card ≤ E.card := card_image_le
  have hall : uncovered G univ (C ∪ T) ⊆ P := by
    intro x hx
    have hy := (mem_filter.mp hx).2
    by_contra h
    have he : x ∈ E :=
      mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun y hcy => hy y (mem_union_left _ hcy)⟩, h⟩
    exact hy (f x) (mem_union_right _ (mem_image_of_mem f he)) (hf x)
  have hi := inside_bound hg ht hp (hc.trans subset_union_left) hall
  let R := uncovered G P C
  let R' := uncovered G univ (C ∪ T)
  have hl : (R \ R').card ≤ T.card := by
    refine choose_neighbours hp (sdiff_subset.trans (filter_subset _ _)) ?_
    intro x hx
    by_contra! h
    apply (mem_sdiff.mp hx).2
    refine mem_filter.mpr ⟨mem_univ _, fun y hy => ?_⟩
    rcases mem_union.mp hy with hy | hy
    · exact (mem_filter.mp (mem_sdiff.mp hx).1).2 y hy
    · exact h y hy
  have hR : R.card ≤ (R \ R').card + R'.card := by
    have h := card_le_card (show R ⊆ (R \ R') ∪ R' from by
      intro x hx
      by_cases h : x ∈ R'
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩))
    exact h.trans (card_union_le _ _)
  have hR' : R'.card ≤ C.card + T.card := hi.trans (card_union_le _ _)
  change R.card ≤ C.card + 2 * E.card
  omega

/-- Many uncovered blocks force a bounded-degree exception outside P. -/
theorem small_exception {D : ℕ} (hg : G.IsAcyclic) (ht : MinSize G t)
    (hp : Pack G P) (hc : core G t ⊆ C)
    (hd : 4 * Fintype.card V + D*C.card < D*(uncovered G P C).card) :
    ∃ b : V, b ∉ P ∧ (block G b).card ≤ D ∧ ∀ y ∈ C, ¬ G.Adj b y := by
  let E := uncovered G univ C \ P
  have h := Nat.mul_le_mul_left D (exception_count hg ht hp hc)
  change D * (uncovered G P C).card ≤ D * (C.card + 2 * E.card) at h
  rw [Nat.mul_add, mul_left_comm D 2] at h
  by_contra hex
  have lo : D * E.card ≤ 2 * Fintype.card V := by
    rcases E.eq_empty_or_nonempty with he | he
    · simp [he]
    calc
      _ = ∑ _ ∈ E, D := by simp [mul_comm]
      _ ≤ ∑ b ∈ E, (block G b).card := by
        refine sum_le_sum fun b hb => ?_
        obtain ⟨hu,hb'⟩ := mem_sdiff.mp hb
        exact le_of_not_ge fun hle => hex ⟨b,hb',hle,(mem_filter.mp hu).2⟩
      _ ≤ ∑ b : V, (block G b).card :=
        sum_le_sum_of_subset (subset_univ _)
      _ ≤ 2 * Fintype.card V := by
        simpa only [block,card_univ] using (forest_degree_sum hg univ
          (he.mono (subset_univ _))).le
  omega

end Forest.Sharp
