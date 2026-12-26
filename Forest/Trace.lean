module

public import Forest.Pins
public import Forest.Separator

@[expose] public section

/-! The two restrictions of one boundary class are separately optimal. -/
noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Forest
namespace Sep
variable {V : Type} [Fintype V] {G : SimpleGraph V} {v : V} {t : ℕ}
variable {S T P : Finset V} {F : Finset (Finset V)} {f d : Prop}

/-- f requires inclusion of v, d requires domination at v. -/
def Side (G : SimpleGraph V) (v : V) (S : Finset V) (f d : Prop) (A : Finset V) :=
  A ⊆ S ∧ (f → v ∈ A) ∧ ∀ x ∈ S, x ≠ v ∨ d → ∃ y ∈ A, G.Adj x y

def liftSet (S : Finset V) (A : Finset ↥S) := A.map (Function.Embedding.subtype _)

omit [Fintype V] in
lemma restrict_family (h : Family F (Side G v S f d) t) :
    ∃ H : Finset (Finset ↥S), F.card = H.card ∧
      Family H (fun A => Side G v S f d (liftSet S A)) t := by
  let c := fun D : Finset V => D.subtype (· ∈ S)
  have hc (D) (hd : D ∈ F) : liftSet S (c D) = D := by
    unfold liftSet c
    rw [subtype_map, filter_true_of_mem (h.2.1 D hd).1.1]
  refine ⟨F.image c,(card_image_of_injOn (fun A ha B hb he =>
    (hc A ha).symm.trans ((congrArg (liftSet S) he).trans (hc B hb)))).symm,
    h.1.image c,?_,?_⟩
  · intro A ha
    obtain ⟨D,hd,rfl⟩ := mem_image.mp ha
    have ce : (c D).card = D.card := by
      simpa [liftSet] using congrArg card (hc D hd)
    simpa only [hc D hd,ce] using h.2.1 D hd
  · intro A ha
    simpa [liftSet] using h.2.2 _ ha

omit [Fintype V] in
lemma side_iff (A : Finset ↥S) :
    Side G v S f d (liftSet S A) ↔
     (f → ∃ hv : v ∈ S, (⟨v,hv⟩ : ↥S) ∈ A) ∧
     ∀ x : ↥S, x.val ≠ v ∨ d → ∃ y ∈ A, (G.induce (S : Set V)).Adj x y := by
  constructor
  · rintro ⟨_,hs,h⟩
    constructor
    · intro hf
      obtain ⟨⟨y,hy⟩,ha,he⟩ := mem_map.mp (hs hf)
      change y = v at he
      subst y
      exact ⟨hy,ha⟩
    · intro x hx
      obtain ⟨y,hy,he⟩ := h _ x.property hx
      obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
      exact ⟨z,hz,he⟩
  · rintro ⟨hs,h⟩
    refine ⟨fun _ hy => A.property_of_mem_map_subtype hy,?_,?_⟩
    · intro hf
      obtain ⟨hv,ha⟩ := hs hf
      exact mem_map.mpr ⟨⟨v,hv⟩,ha,rfl⟩
    · intro x hx hd
      obtain ⟨z,hz,he⟩ := h ⟨x,hx⟩ hd
      exact ⟨z.val,mem_map.mpr ⟨z,hz,rfl⟩,he⟩

lemma congr_family {U : Type} {H : Finset (Finset U)} {R R' : Finset U → Prop}
    (h : Family H R t) (he : ∀ A, R A ↔ R' A) : Family H R' t := by
  rwa [← show R = R' by funext A; exact propext (he A)]

omit [Fintype V] in
theorem plain_side (hg : G.IsAcyclic) (ht : 0 < t) (hd : v ∈ S → d)
    (h : Family F (Side G v S False d) t) :
    ∃ m, HasStats S.card t m ∧ F.card ≤ m := by
  obtain ⟨H,he,hh⟩ := restrict_family h
  have ho : Family H (Dom (G.induce (S : Set V))) t := by
    apply congr_family hh
    intro A
    rw [side_iff]
    exact ⟨fun k x => k.2 x (or_iff_not_imp_left.mpr fun hn => hd ((not_not.mp hn) ▸ x.property)),
      fun k => ⟨False.elim,fun x _ => k x⟩⟩
  rw [he,← Fintype.card_coe]
  exact ordinary (hg.induce _) ht ho

omit [Fintype V] in
theorem pinned_side (hg : G.IsAcyclic) (ht : 0 < t) (hv : v ∈ S)
    (h : Family F (Side G v S True True) t) :
    ∃ m, HasStats (S.card+1) t m ∧ F.card ≤ m := by
  obtain ⟨H,he,hh⟩ := restrict_family h
  let w : ↥S := ⟨v,hv⟩
  have ho : Family H (fun A => w ∈ A ∧ Dom (G.induce (S : Set V)) A) t := by
    apply congr_family hh
    intro A
    rw [side_iff]
    exact ⟨fun k => ⟨(k.1 trivial).choose_spec,fun x => k.2 x (.inr trivial)⟩,
      fun k => ⟨fun _ => ⟨hv,k.1⟩,fun x _ => k.2 x⟩⟩
  rw [he,← Fintype.card_coe]
  exact force (hg.induce _) ht ho

omit [Fintype V] in
theorem supplied_side (hg : G.IsAcyclic) (hv : v ∈ S)
    (h : Family F (Side G v S True False) t) :
    ∃ m, HasStats (S.card+2) (t+1) m ∧ F.card ≤ m := by
  obtain ⟨H,he,hh⟩ := restrict_family h
  let w : ↥S := ⟨v,hv⟩
  have ho : Family H (fun A => w ∈ A ∧ ∀ x, x ≠ w →
      ∃ y ∈ A, (G.induce (S : Set V)).Adj x y) t := by
    apply congr_family hh
    intro A
    rw [side_iff]
    exact ⟨fun k => ⟨(k.1 trivial).choose_spec,fun x hx => k.2 x
      (.inl (fun e => hx (Subtype.ext e)))⟩,
      fun k => ⟨fun _ => ⟨hv,k.1⟩,fun x hx =>
        k.2 x (fun e => (hx.resolve_right id) (congrArg Subtype.val e))⟩⟩
  rw [he,← Fintype.card_coe]
  exact waive (hg.induce _) ho

omit [Fintype V] in
lemma weight {A : Finset V} (hp : Pack G P) (h : Side G v S f d A) :
    ((P ∩ S).erase v).card ≤ A.card := by
  have he : ∀ x ∈ (P ∩ S).erase v, ∃ y ∈ A, G.Adj x y := fun x hx =>
    h.2.2 x (mem_inter.mp (mem_erase.mp hx).2).2 (.inl (mem_erase.mp hx).1)
  have : Nonempty V := ⟨v⟩
  choose! g hg ha using he
  exact card_le_card_of_injOn g (fun _ hx => hg _ hx) fun x hx y hy eq =>
    hp (mem_inter.mp (mem_erase.mp hx).2).1 (mem_inter.mp (mem_erase.mp hy).2).1
      (ha x hx) (eq.symm ▸ ha y hy : G.Adj y (g x))

/-- The selected boundary class injects into a product of minimum families. -/
theorem factor {e k : ℕ} (ht : MinSize G t) (hp : Pack G P)
    (hn : F.Nonempty) (hs : S ∪ T = univ) (hv : v ∈ S)
    (hw : k ≤ ((P ∩ S).erase v).card) (hw' : k ≤ ((P ∩ T).erase v).card)
    (hi : ∀ A B, Side G v S f True A → Side G v T f False B → (A ∩ B).card = e)
    (hf : ∀ D ∈ F, D.card = t ∧ Side G v S f True (D ∩ S) ∧ Side G v T f False (D ∩ T)) :
    ∃ i j L R, i+j = t+e ∧ k ≤ i ∧ k ≤ j ∧
      Family L (Side G v S f True) i ∧ Family R (Side G v T f False) j ∧
      F.card ≤ L.card * R.card := by
  have lb (A B) (ha : Side G v S f True A) (hb : Side G v T f False B) :
      t+e ≤ A.card + B.card := by
    rw [← card_union_add_card_inter,hi _ _ ha hb]
    refine Nat.add_le_add_right (ht.2 _ ?_) _
    intro x
    rcases mem_union.mp (show x ∈ S ∪ T by simp [hs]) with hx | hx
    · obtain ⟨y,hy,he⟩ := ha.2.2 x hx (.inr trivial)
      exact ⟨y,mem_union_left _ hy,he⟩
    · by_cases he : x = v
      · obtain ⟨y,hy,hy'⟩ := ha.2.2 x (he.symm ▸ hv) (.inr trivial)
        exact ⟨y,mem_union_left _ hy,hy'⟩
      · obtain ⟨y,hy,hy'⟩ := hb.2.2 x hx (.inl he)
        exact ⟨y,mem_union_right _ hy,hy'⟩
  have un (D : Finset V) : (D ∩ S) ∪ (D ∩ T) = D := by
    rw [← inter_union_distrib_left,hs,inter_univ]
  have eq (D) (hd : D ∈ F) : (D ∩ S).card + (D ∩ T).card = t+e := by
    obtain ⟨cd,ha,hb⟩ := hf D hd
    rw [← card_union_add_card_inter,un,cd,hi _ _ ha hb]
  obtain ⟨X,hx⟩ := hn
  obtain ⟨_,hxs,hxt⟩ := hf _ hx
  have htot := eq X hx
  let L := F.image (· ∩ S)
  let R := F.image (· ∩ T)
  refine ⟨_,_,L,R,htot,hw.trans (weight hp hxs),hw'.trans (weight hp hxt),
    ⟨⟨_,mem_image_of_mem _ hx⟩,?_,?_⟩,⟨⟨_,mem_image_of_mem _ hx⟩,?_,?_⟩,?_⟩
  · intro A ha
    obtain ⟨D,hd,rfl⟩ := mem_image.mp ha
    obtain ⟨_,hds,hdt⟩ := hf _ hd
    exact ⟨hds,by have := lb _ _ hxs hdt; have := lb _ _ hds hxt; have := eq D hd; omega⟩
  · intro A ha
    have := lb _ _ ha hxt
    omega
  · intro B hb
    obtain ⟨D,hd,rfl⟩ := mem_image.mp hb
    obtain ⟨_,hds,hdt⟩ := hf _ hd
    exact ⟨hdt,by have := lb _ _ hxs hdt; have := lb _ _ hds hxt; have := eq D hd; omega⟩
  · intro B hb
    have := lb _ _ hxs hb
    omega
  · rw [← card_product]
    refine card_le_card_of_injOn (fun D => (D ∩ S,D ∩ T)) (fun D hd =>
      mem_product.mpr ⟨mem_image_of_mem _ hd,mem_image_of_mem _ hd⟩) ?_
    intro A _ B _ he
    exact (un A).symm.trans ((congrArg (fun z : Finset V × Finset V => z.1 ∪ z.2) he).trans (un B))

end Sep
end Forest
