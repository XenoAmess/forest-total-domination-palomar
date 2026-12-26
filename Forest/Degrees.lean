module

public import Forest.EdgeCount

@[expose] public section

/-!
Degree budget for the variable blocks that cannot be paired with a
fixed block. We count degrees only on non-core non-leaves and their
neighbours. This excludes isolated centres after pruning, even when
the original forest has several components.
-/

open Finset
open scoped Classical

namespace Forest
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {t : ℕ} {P : Finset V}

/-- A non-core vertex cannot be the unique neighbour of any vertex. -/
theorem noncore_adj {x y : V} (hx : x ∉ core G t) (hxy : G.Adj x y) :
    2 ≤ G.degree y := by
  obtain ⟨D, hd, hxd⟩ : ∃ D ∈ sols G t, x ∉ D := by simpa [core, and_assoc] using hx
  obtain ⟨z, hz, hyz⟩ := (mem_sols.mp hd).1 y
  rw [← G.card_neighborFinset_eq_degree]
  exact one_lt_card.mpr ⟨x, (G.mem_neighborFinset _ _).mpr hxy.symm,
    z, (G.mem_neighborFinset _ _).mpr hyz, fun he => hxd (he.symm ▸ hz)⟩

/-- All non-core vertices of degree at least two have a combined excess
over degree two of at most the number of core vertices minus two, whenever
there is at least one such non-core vertex. -/
theorem excess (hg : G.IsAcyclic) (Q : Finset V) (hne : Q.Nonempty)
    (hq : ∀ x ∈ Q, x ∉ core G t ∧ 2 ≤ G.degree x) :
    (∑ x ∈ Q, (G.degree x - 2)) + 2 ≤ (core G t).card := by
  let U := univ.filter fun x => x ∉ core G t ∧ 2 ≤ G.degree x
  let H := (core G t).filter fun y => ∃ x ∈ U, G.Adj x y
  let S := U ∪ H
  have hqu : Q ⊆ U := fun x hx => mem_filter.mpr ⟨mem_univ _, hq x hx⟩
  have hh : H ⊆ core G t := filter_subset _ _
  have hdis : Disjoint U H := disjoint_left.mpr fun _ hx hy =>
    (mem_filter.mp hx).2.1 (hh hy)
  have hs : S.Nonempty := hne.mono (hqu.trans subset_union_left)
  have hdeg (x : V) (hx : x ∈ U) : S.filter (G.Adj x) = G.neighborFinset x := by
    ext y
    rw [mem_filter, G.mem_neighborFinset]
    refine ⟨And.right, fun hxy => ⟨?_, hxy⟩⟩
    by_cases hy : y ∈ core G t
    · exact mem_union_right _ (mem_filter.mpr ⟨hy, x, hx, hxy⟩)
    · have h2 := noncore_adj (mem_filter.mp hx).2.1 hxy
      exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hy, h2⟩)
  have hu : (∑ x ∈ U, (S.filter (G.Adj x)).card) =
      (∑ x ∈ U, (G.degree x - 2)) + U.card * 2 := by
    calc
      _ = ∑ x ∈ U, ((G.degree x - 2) + 2) := by
        refine sum_congr rfl fun x hx => ?_
        rw [hdeg x hx, G.card_neighborFinset_eq_degree, Nat.sub_add_cancel (mem_filter.mp hx).2.2]
      _ = _ := by rw [sum_add_distrib, sum_const, smul_eq_mul]
  have hl : H.card ≤ ∑ y ∈ H, (S.filter (G.Adj y)).card := by
    rw [card_eq_sum_ones]
    refine sum_le_sum fun y hy => ?_
    obtain ⟨x, hx, hxy⟩ := (mem_filter.mp hy).2
    exact card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_union_left _ hx, hxy.symm⟩⟩
  have he : (∑ x ∈ S, (S.filter (G.Adj x)).card) + 2 ≤ 2 * S.card := by
    convert forest_degree_sum_gap hg S hs using 1
    congr! 6
  rw [sum_union hdis, card_union_of_disjoint hdis, hu] at he
  have hsum := sum_le_sum_of_subset (f := fun x => G.degree x - 2) hqu
  have hch := card_le_card hh
  omega

/-- The blocks indexed by core vertices can be paired with fixed blocks.
For the others, the sum of their degrees minus one per block is at most
the total domination number minus two. -/
theorem pruning (hg : G.IsAcyclic) (ht : MinSize G t) (hp : Pack G P) (_hc : P.card = t) :
    ∃ A : Finset V, A ⊆ P ∩ free G t ∧ A.card + (P ∩ free G t).card ≤ t ∧
      (∑ x ∈ (P ∩ free G t) \ A, (G.degree x - 1)) ≤ t - 2 := by
  let R := P ∩ free G t
  let A := R ∩ core G t
  let Q := R \ A
  have ha : A ⊆ R := inter_subset_left
  have hc : A.card ≤ (core G t).card := card_le_card inter_subset_right
  have hs : (core G t).card + R.card ≤ t := core_add_free_le ht hp
  refine ⟨A, ha, (Nat.add_le_add_right hc _).trans hs, ?_⟩
  change (∑ x ∈ Q, (G.degree x - 1)) ≤ t - 2
  rcases Q.eq_empty_or_nonempty with h | hne
  · simp [h]
  have hq (x : V) (hx : x ∈ Q) : x ∉ core G t ∧ 2 ≤ G.degree x := by
    obtain ⟨hxr, hxa⟩ := mem_sdiff.mp hx
    refine ⟨fun h => hxa (mem_inter.mpr ⟨hxr, h⟩), ?_⟩
    obtain ⟨y, z, hxy, hxz, hyz⟩ := free_two_neighbours ht (mem_inter.mp hxr).2
    rw [← G.card_neighborFinset_eq_degree]
    exact one_lt_card.mpr ⟨y, (G.mem_neighborFinset _ _).mpr hxy,
      z, (G.mem_neighborFinset _ _).mpr hxz, hyz⟩
  have he := excess hg Q hne hq
  have hsize : Q.card ≤ R.card := card_le_card sdiff_subset
  have heq : (∑ x ∈ Q, (G.degree x - 1)) = (∑ x ∈ Q, (G.degree x - 2)) + Q.card := by
    rw [card_eq_sum_ones, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have := (hq x hx).2
    omega
  omega

end Forest
