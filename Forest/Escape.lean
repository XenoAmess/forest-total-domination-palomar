module

public import Forest.Main
public import Forest.Density

@[expose] public section

noncomputable section
open Finset Real
open scoped Classical
namespace Forest
variable {n t m : ℕ}

theorem density (hs : HasStats n t m) :
    score n t m ≤ 1 / Real.sqrt ((2 * (n:ℝ) - t) / t) ∧
    (0 < score n t m → (2 * (n:ℝ) - t) / t < 4 * (t:ℝ)^2) := by
  obtain ⟨V, i, G, hg, rfl, ht0, ht, rfl⟩ := hs
  obtain ⟨P, hp, hc⟩ := exists_pack hg ht
  obtain ⟨A, ha, hsize, hbudget⟩ := pruning hg ht hp hc
  have hd : ∀ x ∈ P ∩ free G t, 0 < G.degree x :=
    fun x _ => (block_card_eq_degree x (G := G)) ▸ block_pos ht x
  exact ⟨density_sharp ht0 (feasible ht).1 hd ha hsize hbudget
          (sum_degree_le ht hp hc) (log_card_le_sum ht hp hc),
         density_positive ht0 (feasible ht).1 hd ha hsize hbudget
          (sum_degree_le ht hp hc) (log_card_le_sum ht hp hc)⟩

theorem finite_bounds {K : ℕ} (hs : HasStats n t m) (ht : t ≤ K) (h : 0 < score n t m) :
    n ≤ (4*K^2+1)*K ∧ m ≤ 2^n := by
  have ht' : 0 < (t:ℝ) := by exact_mod_cast hs.facts.1
  have hd := (div_lt_iff₀ ht').mp ((density hs).2 h)
  constructor
  · have he : (n:ℝ) ≤ (4*(t:ℝ)^2+1)*t := by linarith
    have hn : n ≤ (4*t^2+1)*t := by exact_mod_cast he
    exact hn.trans (by gcongr)
  · obtain ⟨V, i, G, _, rfl, _, _, rfl⟩ := hs
    simpa using card_le_univ (sols G t)

/-- Every bounded range of total domination numbers misses a whole
neighbourhood of the supremum. -/
theorem escape (K : ℕ) : ∃ c : ℝ, c < L ∧
    ∀ n t m, HasStats n t m → c < score n t m → K < t := by
  let N := (4*K^2+1)*K
  let F := (range (N+1) ×ˢ range (K+1) ×ˢ range (2^N+1)).filter
    fun p => HasStats p.1 p.2.1 p.2.2
  let S := insert (0:ℝ) (F.image fun p => score p.1 p.2.1 p.2.2)
  have h0 : 0 ∈ S := mem_insert_self ..
  obtain ⟨c, hc, hmax⟩ := exists_max_image S id ⟨0, h0⟩
  refine ⟨c, ?_, ?_⟩
  · rcases mem_insert.mp hc with e | hc
    · exact e ▸ L_bounds.1
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hc
    exact nonattainment (mem_filter.mp hp).2
  · intro n t m hs h
    by_contra! ht
    obtain ⟨hn, hm⟩ := finite_bounds hs ht (lt_of_le_of_lt (hmax 0 h0) h)
    have hm' : m ≤ 2^N := hm.trans (Nat.pow_le_pow_right (by decide) hn)
    have hf : (n,t,m) ∈ F := by
      simp only [F, mem_filter, mem_product, mem_range]
      exact ⟨⟨Nat.lt_succ_of_le hn, Nat.lt_succ_of_le ht, Nat.lt_succ_of_le hm'⟩, hs⟩
    exact h.not_ge (hmax _ (mem_insert_of_mem (mem_image.mpr ⟨(n,t,m),hf,rfl⟩)))

end Forest
