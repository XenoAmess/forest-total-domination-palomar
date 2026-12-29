module

public import Exact

@[expose] public section

/-! The finite maximum is defined even below the cutoff for the uniform rate. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Forest.Sharp

theorem two_vertex_stats : ∃ m, HasStats 2 2 m := by
  let G : SimpleGraph Bool := ⊤
  have hcard : Fintype.card Bool = 2 := by decide
  have ha : G.IsAcyclic := SimpleGraph.IsAcyclic.of_card_le_two (by simp)
  refine ⟨(sols G 2).card, Bool, inferInstance, G, ha, hcard, by decide, ?_, rfl⟩
  refine ⟨⟨univ,?_,by simp⟩,?_⟩
  · intro x
    exact ⟨!x,mem_univ _,by cases x <;> simp [G]⟩
  · intro D h
    obtain ⟨x,hx,_⟩ := h true
    obtain ⟨y,hy,hxy⟩ := h x
    exact one_lt_card.mpr ⟨x,hx,y,hy,hxy.ne⟩

theorem best_all {N : ℕ} (hN : 2 ≤ N) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (u : ℕ),
      G.IsTree ∧ Fintype.card V ≤ N ∧ 0 < u ∧ MinSize G u ∧
      ∀ n t m, HasStats n t m → n ≤ N → score n t m ≤ score (Fintype.card V) u (sols G u).card := by
  let F := (range (N+1) ×ˢ range (N+1) ×ˢ range (2^N+1)).filter
    fun p => HasStats p.1 p.2.1 p.2.2
  have mem {n t m} (hs : HasStats n t m) (hn : n ≤ N) : (n,t,m) ∈ F := by
    have ht := hs.facts.2.1.trans hn
    have hm : m ≤ 2^N := by
      obtain ⟨V, i, G, _, rfl, _, _, rfl⟩ := hs
      exact le_trans (by simpa using card_le_univ (sols G t) :
        (sols G t).card ≤ 2^Fintype.card V) (Nat.pow_le_pow_right (by decide) hn)
    simp only [F,mem_filter,mem_product,mem_range]
    exact ⟨⟨Nat.lt_succ_of_le hn,Nat.lt_succ_of_le ht,Nat.lt_succ_of_le hm⟩,hs⟩
  obtain ⟨a,ha⟩ := two_vertex_stats
  obtain ⟨⟨n,t,m⟩,hf,hmax⟩ := exists_max_image F (fun p => score p.1 p.2.1 p.2.2) ⟨_,mem ha hN⟩
  obtain ⟨V,iV,G,u,hg,hc,hu,ht,hn,_,he⟩ := tree_reduction (mem_filter.mp hf).2
  have hnn : n < N+1 := mem_range.mp (mem_product.mp (mem_filter.mp hf).1).1
  exact ⟨V,iV,G,u,⟨hc,hg⟩,hn.trans (Nat.le_of_lt_succ hnn),hu,ht,
    fun _ _ _ hs hn' => (hmax _ (mem hs hn')).trans he⟩

/-- The domain of the finite maximum in the manuscript. -/
def treeValues (N : ℕ) : Set ℝ := {z | ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (t : ℕ),
  G.IsTree ∧ Fintype.card V ≤ N ∧ 0 < t ∧ MinSize G t ∧
  z = exp (score (Fintype.card V) t (sols G t).card)}

theorem finite_max_exists {N : ℕ} (hN : 2 ≤ N) : ∃ x, IsGreatest (treeValues N) x := by
  obtain ⟨V,i,G,t,hg,hn,ht,hm,hmax⟩ := best_all hN
  refine ⟨_,⟨V,i,G,t,hg,hn,ht,hm,rfl⟩,?_⟩
  rintro _ ⟨W,j,H,u,hh,hn',hu,hm',rfl⟩
  exact exp_le_exp.mpr (hmax _ _ _ ⟨W,j,H,hh.2,rfl,hu,hm',rfl⟩ hn')

theorem finite_max_mono {N M : ℕ} (h : N ≤ M) {x y : ℝ}
    (hx : IsGreatest (treeValues N) x) (hy : IsGreatest (treeValues M) y) : x ≤ y := by
  obtain ⟨V,i,G,t,hg,hn,ht,hm,he⟩ := hx.1
  exact hy.2 ⟨V,i,G,t,hg,hn.trans h,ht,hm,he⟩

theorem sharp_log_ratio {N : ℕ} (hN : 33000 ≤ N) {S_N : ℝ}
    (h : IsGreatest (treeValues N) S_N) :
    0 < gapConstant ∧ gapConstant / (N:ℝ) ≤ log (exp L / S_N) ∧
    log (exp L / S_N) ≤ 90000 / (N:ℝ) := by
  obtain ⟨V,i,G,t,hg,hn,ht,hm,he⟩ := h.1
  rw [he]
  exact any_best_sharp hN hg hn ht hm fun W j H u hh hn' hu hm' =>
    (h.2 ⟨W,j,H,u,hh,hn',hu,hm',rfl⟩).trans he.le

theorem avoid_partition {V : Type} [Fintype V] (G : SimpleGraph V) (t : ℕ) (b : V) :
    avoid G t b ∅ = relaxed G t b ∧
    avoid G t b (block G b) = relaxed G t b \ sols G t := by
  refine ⟨by simp [avoid],?_⟩
  ext D
  rw [avoid,mem_filter,mem_sdiff]
  constructor
  · rintro ⟨hd,ha⟩
    refine ⟨hd,fun hs => ?_⟩
    obtain ⟨y,hy,hby⟩ := (mem_sols.mp hs).1 b
    exact ha y (mem_block.mpr hby) hy
  · rintro ⟨hd,hs⟩
    refine ⟨hd,fun y hy hm => hs (mem_sols.mpr ⟨?_,(mem_relaxed.mp hd).1⟩)⟩
    intro x
    by_cases hx : x = b
    · exact ⟨y,hm,hx.symm ▸ mem_block.mp hy⟩
    · exact (mem_relaxed.mp hd).2 x hx

theorem avoid_exact {V : Type} [Fintype V] (G : SimpleGraph V) (t : ℕ) (b : V) :
    (avoid G t b ∅).card = (relaxed G t b).card ∧
    (avoid G t b (block G b)).card = (relaxed G t b).card - (sols G t).card := by
  rw [(avoid_partition G t b).1,(avoid_partition G t b).2]
  exact ⟨rfl,card_sdiff_of_subset (sols_subset_relaxed G t b)⟩

end Forest.Sharp
