module

public import Forest.Packing

@[expose] public section

/-! A separator balanced on the vertices of a prescribed set. -/

noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Forest
namespace Sep
variable {V : Type} [Fintype V] {G : SimpleGraph V} {v : V} {A : Finset V}

/-- No edge crosses the cut except through v. -/
def Closed (G : SimpleGraph V) (v : V) (A : Finset V) :=
  ∀ ⦃x y⦄, x ∈ A → y ∉ A → G.Adj x y → x = v ∨ y = v

lemma flip (h : Closed G v A) : Closed G v Aᶜ := by
  intro x y hx hy he
  exact (h (not_not.mp (mt mem_compl.mpr hy)) (mem_compl.mp hx) he.symm).symm

omit [Fintype V] in
lemma twig (hg : G.IsAcyclic) (h : Closed G v A) (hv : v ∉ A)
    (hne : A.Nonempty) :
    ∃ B ⊆ A, B.Nonempty ∧ Closed G v (A \ B) ∧ ∃ w ∈ B, Closed G w B := by
  obtain ⟨a,ha⟩ := hne
  let H := G.deleteIncidenceSet v
  let B := A.filter (H.Reachable a)
  have hb : a ∈ B := mem_filter.mpr ⟨ha,.rfl⟩
  have sub : B ⊆ A := filter_subset _ _
  have bne {x} (hx : x ∈ A) : x ≠ v := by rintro rfl; exact hv hx
  have hc : ∀ ⦃x y⦄, x ∈ B → G.Adj x y → y ∉ B → y = v := by
    intro x y hx he hy
    by_contra hn
    apply hy
    have hya : y ∈ A := by
      by_contra nh
      exact (h (sub hx) nh he).elim (bne (sub hx)) hn
    exact mem_filter.mpr ⟨hya, (mem_filter.mp hx).2.trans
      (deleteIncidenceSet_adj.mpr ⟨he, bne (sub hx), hn⟩).reachable⟩
  refine ⟨B, sub, ⟨_,hb⟩, ?_, ?_⟩
  · intro x y hx hy he
    obtain ⟨hxa,hxb⟩ := mem_sdiff.mp hx
    by_cases hya : y ∈ A
    · exact .inl (hc (by by_contra hn; exact hy (mem_sdiff.mpr ⟨hya,hn⟩)) he.symm hxb)
    · exact h hxa hya he
  · by_cases hex : ∃ w ∈ B, G.Adj v w
    · obtain ⟨w,hw,hew⟩ := hex
      refine ⟨w,hw,?_⟩
      intro x y hx hy he
      obtain rfl := hc hx he hy
      left
      by_contra hn
      have hsub : H ≤ G.deleteEdges {s(y,w)} :=
        deleteEdges_anti (Set.singleton_subset_iff.mpr (G.mk'_mem_incidenceSet_left_iff.mpr hew))
      have had : (G.deleteEdges {s(y,w)}).Adj y x :=
        deleteEdges_adj.mpr ⟨he.symm, fun eq => hn (Sym2.congr_right.mp (Set.mem_singleton_iff.mp eq))⟩
      exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hg hew)
        (had.reachable.trans (((mem_filter.mp hx).2.symm.trans (mem_filter.mp hw).2).mono hsub))
    · refine ⟨a,hb,?_⟩
      intro x y hx hy he
      exact (hex ⟨x,hx,(hc hx he hy) ▸ he.symm⟩).elim

lemma cut_sum (P A : Finset V) : (P ∩ A).card + (P ∩ Aᶜ).card = P.card := by
  rw [← card_union_of_disjoint, ← inter_union_distrib_left]
  · simp
  · exact disjoint_left.mpr fun _ hm hn => mem_compl.mp (mem_inter.mp hn).2 (mem_inter.mp hm).2

/-- Both orientations contain at least r marked vertices. -/
theorem balanced (hg : G.IsAcyclic) (P : Finset V) (r : ℕ) (hr : 0 < r)
    (hsize : 3*r ≤ P.card) :
    ∃ (v : V) (A : Finset V), Closed G v A ∧ r ≤ (P ∩ A).card ∧ r ≤ (P ∩ Aᶜ).card := by
  obtain ⟨w,_⟩ := card_pos.mp (show 0 < P.card by omega)
  let U := (univ : Finset (Finset V)).filter fun T =>
    r < (P ∩ T).card ∧ ∃ v ∈ T, Closed G v T
  have hu : univ ∈ U := mem_filter.mpr ⟨mem_univ _, by simpa using (show r < P.card by omega),
    w,mem_univ _, fun _ _ _ hn => (hn (mem_univ _)).elim⟩
  obtain ⟨T,ht,hmin⟩ := exists_min_image U card ⟨_,hu⟩
  obtain ⟨hl,v,hv,hT⟩ := (mem_filter.mp ht).2
  by_cases hs : (P ∩ T).card ≤ 2*r
  · exact ⟨v,T,hT,hl.le,by have := cut_sum P T; omega⟩
  let Z := T.erase v
  have hz : r ≤ (P ∩ Z).card := by
    have hsub : P ∩ T ⊆ insert v (P ∩ Z) := by
      intro x hx
      obtain ⟨hx,hy⟩ := mem_inter.mp hx
      by_cases he : x = v
      · simp [he]
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hx,mem_erase.mpr ⟨he,hy⟩⟩)
    have := (card_le_card hsub).trans (card_insert_le ..)
    omega
  have hc : Closed G v Z := by
    intro x y hx hy he
    by_cases heq : y = v
    · exact .inr heq
    exact hT (mem_erase.mp hx).2 (fun hm => hy (mem_erase.mpr ⟨heq,hm⟩)) he
  let W := (univ : Finset (Finset V)).filter fun A => A ⊆ Z ∧ r ≤ (P ∩ A).card ∧ Closed G v A
  obtain ⟨A,ha,hma⟩ := exists_min_image W card
    ⟨Z,mem_filter.mpr ⟨mem_univ _,Subset.rfl,hz,hc⟩⟩
  obtain ⟨hsub,hrA,hcA⟩ := (mem_filter.mp ha).2
  have hne : A.Nonempty := (card_pos.mp (hr.trans_le hrA)).mono inter_subset_right
  obtain ⟨B,hba,hb,hd,y,hy,hcB⟩ := twig hg hcA (fun h => notMem_erase _ _ (hsub h)) hne
  have hsmall : (P ∩ B).card ≤ r := by
    by_contra! hn
    have hm := hmin B (mem_filter.mpr ⟨mem_univ _,hn,y,hy,hcB⟩)
    exact (not_lt_of_ge hm) ((card_le_card (hba.trans hsub)).trans_lt (card_erase_lt_of_mem hv))
  have hrest : (P ∩ (A \ B)).card < r := by
    by_contra! hn
    have hm := hma _ (mem_filter.mpr ⟨mem_univ _,sdiff_subset.trans hsub,hn,hd⟩)
    obtain ⟨z,hz'⟩ := hb
    exact hm.not_gt (card_lt_card ⟨sdiff_subset,fun he => (mem_sdiff.mp (he (hba hz'))).2 hz'⟩)
  have hsum : (P ∩ A).card ≤ (P ∩ B).card + (P ∩ (A \ B)).card := by
    refine le_trans (card_le_card ?_) (card_union_le ..)
    intro x hx
    simp only [mem_inter,mem_union,mem_sdiff] at *
    tauto
  exact ⟨v,A,hcA,hrA,by have := cut_sum P A; omega⟩
end Sep
end Forest
