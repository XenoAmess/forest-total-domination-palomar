module

public import Sharp.Defs

@[expose] public section

/-!
At the cost of temporarily leaving a single vertex free, the choices in each of
the opposite-colour branches can be exchanged between two solutions.  Comparing
pairs gives a lower bound for a simultaneous omission without assuming that the
choices were independent in the original family.
-/

noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Forest.Sharp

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

def mix (p : V → Prop) (D E : Finset V) : Finset V :=
  E.filter p ∪ D.filter fun z => ¬ p z

lemma mem_mix {p : V → Prop} {D E : Finset V} {z : V} :
    z ∈ mix p D E ↔ (z ∈ E ∧ p z) ∨ (z ∈ D ∧ ¬ p z) := by
  simp only [mix, mem_union, mem_filter]

lemma mix_mix (p : V → Prop) (D E : Finset V) :
    mix p (mix p D E) (mix p E D) = D := by
  ext z
  by_cases h : p z <;> simp [mem_mix, h]

lemma mix_card (p : V → Prop) (D E : Finset V) :
    (mix p D E).card = (E.filter p).card + (D.filter fun z => ¬ p z).card := by
  apply card_union_of_disjoint
  exact Finset.disjoint_left.mpr fun _ he hd => (mem_filter.mp hd).2 (mem_filter.mp he).2

variable [Fintype V] {t : ℕ} {P : Finset V} {K : ℝ}

lemma mix_lower {p : V → Prop}
    (hcst : ∀ x, x ≠ b → ∀ y z, G.Adj x y → G.Adj x z → (p y ↔ p z))
    (hp : Pack G P) (hc : P.card = t) (hn : b ∉ P)
    {D E : Finset V} (hd : D ∈ relaxed G t b) (he : E ∈ relaxed G t b) :
    t ≤ (mix p D E).card ∧ ∀ x, x ≠ b → ∃ y ∈ mix p D E, G.Adj x y := by
  have hcov (x : V) (hx : x ≠ b) : ∃ y ∈ mix p D E, G.Adj x y := by
    obtain ⟨y,hy,hxy⟩ := (mem_relaxed.mp hd).2 x hx
    obtain ⟨z,hz,hxz⟩ := (mem_relaxed.mp he).2 x hx
    by_cases h : p y
    · exact ⟨z,mem_mix.mpr (.inl ⟨hz,(hcst x hx y z hxy hxz).mp h⟩),hxz⟩
    · exact ⟨y,mem_mix.mpr (.inr ⟨hy,h⟩),hxy⟩
  refine ⟨?_,hcov⟩
  have hsel (x : ↥P) : ∃ y : ↥(mix p D E), G.Adj x.val y.val := by
    obtain ⟨y,hy,hxy⟩ := hcov x.val (fun h => hn (h ▸ x.property))
    exact ⟨⟨y,hy⟩,hxy⟩
  choose f hf using hsel
  rw [← hc]
  apply card_le_card_of_injective (f := f)
  intro x y eq
  exact Subtype.ext (hp x.property y.property (hf x) (eq.symm ▸ hf y : G.Adj y (f x)))

lemma mix_valid {p : V → Prop}
    (hcst : ∀ x, x ≠ b → ∀ y z, G.Adj x y → G.Adj x z → (p y ↔ p z))
    (hp : Pack G P) (hc : P.card = t) (hn : b ∉ P)
    {D E : Finset V} (hd : D ∈ relaxed G t b) (he : E ∈ relaxed G t b) :
    mix p D E ∈ relaxed G t b := by
  obtain ⟨hl,hcov⟩ := mix_lower hcst hp hc hn hd he
  have hr := (mix_lower hcst hp hc hn he hd).1
  refine mem_relaxed.mpr ⟨?_,hcov⟩
  have hd' := (mem_relaxed.mp hd).1
  have he' := (mem_relaxed.mp he).1
  have sd := card_filter_add_card_filter_not (s := D) p
  have se := card_filter_add_card_filter_not (s := E) p
  rw [mix_card] at hl hr ⊢
  omega

def avoid (G : SimpleGraph V) (t : ℕ) (b : V) (S : Finset V) :=
  (relaxed G t b).filter fun D => ∀ z ∈ S, z ∉ D

/-- Exchange the branch of y in the two solutions, leaving every other
neighbour of b in its original solution. Since the second solution avoids y,
it dominates b via another neighbour and so still dominates b after the swap. -/
lemma exchange (hg : G.IsAcyclic) (hp : Pack G P) (hc : P.card = t) (hn : b ∉ P)
    {S : Finset V} (hs : S ⊆ block G b) {y : V} (hy : G.Adj b y) (hys : y ∉ S) :
    (avoid G t b S).card * misses G t y ≤
      (avoid G t b (insert y S)).card * (sols G t).card := by
  let p := fun z => branchLabel hg b z = branchLabel hg b y
  have hcst : ∀ x, x ≠ b → ∀ u v, G.Adj x u → G.Adj x v → (p u ↔ p v) := by
    intro x hx u v hu hv
    simp only [p,branchLabel_const hg hx hu hv]
  let f : Finset V × Finset V → Finset V × Finset V :=
    fun a => (mix p a.1 a.2,mix p a.2 a.1)
  have hinv : Function.Involutive f := by
    rintro ⟨D,E⟩
    simp only [f,mix_mix]
  unfold misses
  rw [← card_product, ← card_product]
  apply card_le_card_of_injOn f _ hinv.injective.injOn
  rintro ⟨D,E⟩ h
  obtain ⟨hd,he⟩ := mem_product.mp h
  obtain ⟨hd,hD⟩ := mem_filter.mp hd
  obtain ⟨he,hE⟩ := mem_filter.mp he
  have he' := sols_subset_relaxed G t b he
  have hgood : mix p E D ∈ sols G t := by
    obtain ⟨hec,hcov⟩ := mem_relaxed.mp (mix_valid hcst hp hc hn he' hd)
    refine mem_sols.mpr ⟨?_,hec⟩
    intro x
    by_cases hx : x = b
    · subst x
      obtain ⟨z,hz,hbz⟩ := (mem_sols.mp he).1 b
      have hnz : ¬ p z := fun hz' => hE ((branchLabel_inj hg hbz hy hz') ▸ hz)
      exact ⟨z,mem_mix.mpr (.inr ⟨hz,hnz⟩),hbz⟩
    · exact hcov x hx
  refine mem_product.mpr ⟨mem_filter.mpr ⟨mix_valid hcst hp hc hn hd he',?_⟩,hgood⟩
  intro z hz hz'
  rcases mem_mix.mp (show z ∈ mix p D E from hz') with h | h
  · have hzb : G.Adj b z := by
      rcases mem_insert.mp hz with rfl | hzs
      · exact hy
      · exact mem_block.mp (hs hzs)
    exact hE ((branchLabel_inj hg hzb hy h.2) ▸ h.1)
  · rcases mem_insert.mp hz with rfl | hzs
    · exact h.2 rfl
    · exact hD z hzs h.1

lemma avoid_bound (hg : G.IsAcyclic) (ht : MinSize G t)
    (hp : Pack G P) (hc : P.card = t) (hn : b ∉ P) (hk : 2 ≤ K)
    (hu : ∀ y ∈ popular G t K, ¬ G.Adj b y)
    (S : Finset V) (hs : S ⊆ block G b) :
    (1 / K^2) ^ S.card * ((relaxed G t b).card : ℝ) ≤ ((avoid G t b S).card : ℝ) := by
  have hm : 0 < ((sols G t).card : ℝ) := by exact_mod_cast (feasible ht).2
  have hk' : 0 < K := by linarith
  induction S using Finset.induction_on with
  | empty =>
    simp [avoid]
  | @insert y S hys ih =>
    have hy := mem_block.mp (hs (mem_insert_self y S))
    have hs' := (insert_subset_iff.mp hs).2
    have hmiss : ((sols G t).card : ℝ) ≤ K^2 * (misses G t y : ℝ) := by
      exact le_of_not_gt fun h => hu y (mem_filter.mpr ⟨mem_univ _,h⟩) hy
    have hex : ((avoid G t b S).card : ℝ) * misses G t y ≤
        (avoid G t b (insert y S)).card * ((sols G t).card : ℝ) := by
      exact_mod_cast exchange hg hp hc hn hs' hy hys
    rw [card_insert_of_notMem hys,pow_succ',mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left (ih hs') (by positivity)) ?_
    rw [one_div,inv_mul_le_iff₀ (by positivity : (0:ℝ) < K^2)]
    apply le_of_mul_le_mul_right _ hm
    calc
      _ ≤ ((avoid G t b S).card : ℝ) * (K^2 * misses G t y) :=
        mul_le_mul_of_nonneg_left hmiss (Nat.cast_nonneg _)
      _ = K^2 * (((avoid G t b S).card : ℝ) * misses G t y) := by ring
      _ ≤ K^2 * ((avoid G t b (insert y S)).card * ((sols G t).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hex (sq_nonneg _)
      _ = _ := by ring

/-- If every neighbour of b is omitted in at least a K⁻² fraction of
the original solutions, allowing an exception at b gives a relative gain. -/
lemma omission_fraction (hg : G.IsAcyclic) (ht : MinSize G t) (hp : Pack G P) (hc : P.card = t)
    (hn : b ∉ P) (hk : 2 ≤ K) (hu : ∀ y ∈ popular G t K, ¬ G.Adj b y) :
    ((sols G t).card : ℝ) + (1 / K^2) ^ (block G b).card * ((relaxed G t b).card : ℝ) ≤
      ((relaxed G t b).card : ℝ) := by
  have hr := avoid_bound hg ht hp hc hn hk hu _ (Subset.rfl : block G b ⊆ _)
  have hd : Disjoint (sols G t) (avoid G t b (block G b)) := by
    apply Finset.disjoint_left.mpr
    intro D hD hD'
    obtain ⟨y,hy,hadj⟩ := (mem_sols.mp hD).1 b
    exact (mem_filter.mp hD').2 y (mem_block.mpr hadj) hy
  have hs : sols G t ∪ avoid G t b (block G b) ⊆ relaxed G t b :=
    union_subset (sols_subset_relaxed ..) (filter_subset ..)
  have hc' := card_le_card hs
  rw [card_union_of_disjoint hd] at hc'
  exact (add_le_add (le_refl _) hr).trans (by exact_mod_cast hc')

/-- A uniform miss rate at each neighbour translates into a lower bound
on the logarithmic gain obtained by relaxing the requirement at b. -/
theorem fraction (hg : G.IsAcyclic) (ht : MinSize G t) (hp : Pack G P) (hc : P.card = t)
    (hn : b ∉ P) (hk : 2 ≤ K) (hu : ∀ y ∈ popular G t K, ¬ G.Adj b y) :
    (1 / (K^2)) ^ (block G b).card ≤
      Real.log ((relaxed G t b).card : ℝ) - Real.log ((sols G t).card : ℝ) := by
  have hm : 0 < ((sols G t).card : ℝ) := by exact_mod_cast (feasible ht).2
  have hr : 0 < ((relaxed G t b).card : ℝ) :=
    hm.trans_le (Nat.cast_le.mpr (card_le_card (sols_subset_relaxed G t b)))
  have h := omission_fraction hg ht hp hc hn hk hu
  have hm' : ((sols G t).card : ℝ) / (relaxed G t b).card ≤
      1 - (1 / K^2) ^ (block G b).card := by
    rw [div_le_iff₀ hr, sub_mul, one_mul]
    exact le_sub_iff_add_le.mpr h
  have hlog := Real.log_le_sub_one_of_pos (div_pos hm hr)
  rw [Real.log_div hm.ne' hr.ne'] at hlog
  linarith only [hm',hlog]

end Forest.Sharp
