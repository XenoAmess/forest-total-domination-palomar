module

public import Forest.Trace

@[expose] public section

/-! A multiplicative separator inequality for minimum total domination. -/
noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Forest
namespace Sep
variable {V : Type} [Fintype V] {G : SimpleGraph V} {v : V} {t k : ℕ}
variable {P A S T : Finset V} {F : Finset (Finset V)}

lemma halve {U : Type} (E : Finset U) (p : U → Prop) :
    ∃ H ⊆ E, E.card ≤ 2*H.card ∧ ((∀ x ∈ H, p x) ∨ ∀ x ∈ H, ¬p x) := by
  have := card_filter_add_card_filter_not (s := E) p
  by_cases h : E.card ≤ 2*(E.filter p).card
  · exact ⟨_,filter_subset ..,h,.inl fun _ hx => (mem_filter.mp hx).2⟩
  · exact ⟨E.filter (fun x => ¬ p x),filter_subset ..,by omega,.inr fun _ hx => (mem_filter.mp hx).2⟩

def supplies (G : SimpleGraph V) (v : V) (S D : Finset V) := ∃ y ∈ D ∩ S, G.Adj v y

lemma orient (hg : G.IsAcyclic) (t : ℕ)
    (h : 3*(k+1) ≤ P.card) :
    ∃ v S F, v ∈ S ∧ Closed G v S ∧ k ≤ ((P ∩ S).erase v).card ∧
      k ≤ ((P ∩ Sᶜ).erase v).card ∧ (sols G t).card ≤ 2*F.card ∧
      F ⊆ sols G t ∧ ∀ D ∈ F, supplies G v S D := by
  obtain ⟨v,A,hc,ha,hb⟩ := balanced hg P _ (by omega) h
  obtain ⟨H,hh,hm,hcase⟩ := halve (sols G t) (supplies G v A)
  have aux (B : Finset V) (hc : Closed G v B) (hl : k+1 ≤ (P ∩ B).card)
      (hr : k+1 ≤ (P ∩ Bᶜ).card) (hd : ∀ D ∈ H, supplies G v B D) :
      v ∈ insert v B ∧ Closed G v (insert v B) ∧ k ≤ ((P ∩ insert v B).erase v).card ∧
      k ≤ ((P ∩ (insert v B)ᶜ).erase v).card ∧ (sols G t).card ≤ 2*H.card ∧
      H ⊆ sols G t ∧ ∀ D ∈ H, supplies G v (insert v B) D := by
    refine ⟨mem_insert_self ..,?_,?_,?_,hm,hh,?_⟩
    · intro x y hx hy he
      rcases mem_insert.mp hx with rfl | hx
      · exact .inl rfl
      · exact hc hx (fun hy' => hy (mem_insert_of_mem hy')) he
    · have sub : P ∩ B ⊆ insert v ((P ∩ insert v B).erase v) := by
        intro x hx
        simp only [mem_insert,mem_erase,mem_inter] at hx ⊢
        tauto
      have := (card_le_card sub).trans (card_insert_le ..)
      omega
    · have sub : P ∩ Bᶜ ⊆ insert v ((P ∩ (insert v B)ᶜ).erase v) := by
        intro x hx
        simp only [mem_insert,mem_erase,mem_inter,mem_compl] at hx ⊢
        tauto
      have := (card_le_card sub).trans (card_insert_le ..)
      omega
    · intro D hD
      obtain ⟨y,hy,he⟩ := hd D hD
      exact ⟨y,mem_inter.mpr ⟨(mem_inter.mp hy).1,mem_insert_of_mem (mem_inter.mp hy).2⟩,he⟩
  rcases hcase with hd | hd
  · exact ⟨v,_,H,aux A hc ha hb hd⟩
  · refine ⟨v,_,H,aux Aᶜ (flip hc) hb (by simpa) ?_⟩
    intro D hD
    obtain ⟨y,hy,he⟩ := (mem_sols.mp (hh hD)).1 v
    exact ⟨y,mem_inter.mpr ⟨hy,mem_compl.mpr (fun hya =>
      hd D hD ⟨y,mem_inter.mpr ⟨hy,hya⟩,he⟩)⟩,he⟩

/-- Each part has total domination number at least k. The two possible
overheads (order, total domination number) are (0,0) and (4,2). -/
theorem divide {n m : ℕ} (hs : HasStats n t m) (hk : 0 < k) (hl : 3*(k+1) ≤ t) :
    ∃ n₁ n₂ i j a b, HasStats n₁ i a ∧ HasStats n₂ j b ∧ k ≤ i ∧ k ≤ j ∧
      ((n₁+n₂ = n ∧ i+j = t) ∨ (n₁+n₂ = n+4 ∧ i+j = t+2)) ∧ m ≤ 4*(a*b) := by
  obtain ⟨V,iV,G,hg,rfl,_,ht,rfl⟩ := hs
  obtain ⟨P,hp,cp⟩ := exists_pack hg ht
  obtain ⟨v,S,E,hv,hc,hw,hw',hm,he,hd⟩ := orient (P := P) (k := k) hg t (by omega)
  obtain ⟨F,hf,hf',casesF⟩ := halve E (fun D => v ∈ D)
  have bound : (sols G t).card ≤ 4*F.card := by omega
  have hn : F.Nonempty := card_pos.mp (by have := (feasible ht).2; omega)
  have ha (D) (hD : D ∈ F) := mem_sols.mp (he (hf hD))
  have cover (D) (hD : D ∈ F) : ∀ x ∈ S, ∃ y ∈ D ∩ S, G.Adj x y := by
    intro x hx
    by_cases hxv : x = v
    · subst x
      exact hd D (hf hD)
    obtain ⟨y,hy,hxy⟩ := (ha D hD).1 x
    refine ⟨y,mem_inter.mpr ⟨hy,?_⟩,hxy⟩
    by_contra hys
    exact hys (((hc hx hys hxy).resolve_left hxv).symm ▸ hv)
  have size : S.card + Sᶜ.card = Fintype.card V := by
    rw [← card_union_add_card_inter]; simp
  rcases casesF with sel | skip
  · let T := insert v Sᶜ
    have ht' : v ∈ T := mem_insert_self ..
    have wt : k ≤ ((P ∩ T).erase v).card := by
      apply hw'.trans
      apply card_le_card
      intro x hx
      obtain ⟨hne,hx⟩ := mem_erase.mp hx
      exact mem_erase.mpr ⟨hne,mem_inter.mpr ⟨(mem_inter.mp hx).1,
        mem_insert_of_mem (mem_inter.mp hx).2⟩⟩
    have hu : S ∪ T = univ := by ext; simp [T]
    have hi (A B) (hA : Side G v S True True A) (hB : Side G v T True False B) :
        (A ∩ B).card = 1 := by
      apply card_eq_one.mpr
      refine ⟨v,?_⟩
      ext x
      simp only [mem_inter,mem_singleton]
      exact ⟨fun h => (mem_insert.mp (hB.1 h.2)).resolve_right
        (fun h' => mem_compl.mp h' (hA.1 h.1)),fun e =>
          e.symm ▸ And.intro (hA.2.1 trivial) (hB.2.1 trivial)⟩
    have hx (D) (hD : D ∈ F) : D.card = t ∧ Side G v S True True (D ∩ S) ∧
        Side G v T True False (D ∩ T) := by
      refine ⟨(ha D hD).2,⟨inter_subset_right,fun _ => mem_inter.mpr ⟨sel _ hD,hv⟩,
        fun x hx _ => cover _ hD x hx⟩,inter_subset_right,fun _ =>
          mem_inter.mpr ⟨sel _ hD,ht'⟩,?_⟩
      intro x hx hne
      have hnv := hne.resolve_right id
      have hxs := (mem_insert.mp hx).resolve_left hnv
      obtain ⟨y,hy,hxy⟩ := (ha D hD).1 x
      refine ⟨y,mem_inter.mpr ⟨hy,?_⟩,hxy⟩
      by_cases hy' : y ∈ S
      · exact mem_insert.mpr (.inl ((hc hy' (mem_compl.mp hxs) hxy.symm).resolve_right hnv))
      · exact mem_insert_of_mem (mem_compl.mpr hy')
    obtain ⟨i,j,L,R,ce,ki,kj,hL,hR,hb⟩ := factor ht hp hn hu hv hw wt hi hx
    obtain ⟨a,hs₁,hle⟩ := pinned_side hg (hk.trans_le ki) hv hL
    obtain ⟨b,hs₂,hre⟩ := supplied_side hg ht' hR
    have ct : T.card = Sᶜ.card+1 := card_insert_of_notMem (by simp [hv])
    exact ⟨_,_,_,_,_,_,hs₁,hs₂,ki,by omega,.inr ⟨by omega,by omega⟩,
      bound.trans (Nat.mul_le_mul_left 4 (hb.trans (Nat.mul_le_mul hle hre)))⟩
  · have hu : S ∪ Sᶜ = univ := by simp
    have hi (A B) (hA : Side G v S False True A) (hB : Side G v Sᶜ False False B) :
        (A ∩ B).card = 0 := by
      rw [card_eq_zero,← disjoint_iff_inter_eq_empty]
      exact disjoint_left.mpr fun _ hx hy => mem_compl.mp (hB.1 hy) (hA.1 hx)
    have hx (D) (hD : D ∈ F) : D.card = t ∧ Side G v S False True (D ∩ S) ∧
        Side G v Sᶜ False False (D ∩ Sᶜ) := by
      refine ⟨(ha D hD).2,⟨inter_subset_right,False.elim,fun x hx _ => cover _ hD x hx⟩,
        inter_subset_right,False.elim,?_⟩
      intro x hx hne
      obtain ⟨y,hy,hxy⟩ := (ha D hD).1 x
      refine ⟨y,mem_inter.mpr ⟨hy,mem_compl.mpr (fun hys => ?_)⟩,hxy⟩
      have eq := (hc hys (mem_compl.mp hx) hxy.symm).resolve_right (hne.resolve_right id)
      exact skip _ hD (eq ▸ hy)
    obtain ⟨i,j,L,R,ce,ki,kj,hL,hR,hb⟩ := factor ht hp hn hu hv hw hw' hi hx
    obtain ⟨a,hs₁,hle⟩ := plain_side hg (hk.trans_le ki) (fun _ => trivial) hL
    obtain ⟨b,hs₂,hre⟩ := plain_side hg (hk.trans_le kj) (fun h => mem_compl.mp h hv) hR
    exact ⟨_,_,_,_,_,_,hs₁,hs₂,ki,kj,.inl ⟨size,ce⟩,
      bound.trans (Nat.mul_le_mul_left 4 (hb.trans (Nat.mul_le_mul hle hre)))⟩

end Sep
end Forest
