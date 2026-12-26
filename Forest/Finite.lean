module

public import Forest.Loss
public import Forest.Components
public import Forest.Lower

@[expose] public section

/-! The global supremum has a certified finite search approximation. -/
noncomputable section
open Real Finset SimpleGraph
open scoped Classical
namespace Forest
namespace Sep

lemma log_power {b k : ℕ} (h : 30^k ≤ b) : (k:ℝ)*Real.log 30 ≤ Real.log b := by
  have h' := Real.log_le_log (pow_pos (by norm_num : (0:ℝ)<30) k)
    (show (30:ℝ)^k ≤ b by exact_mod_cast h)
  rwa [Real.log_pow] at h'

/-- The initial lower level is witnessed by an ordinary tree. -/
theorem seed (h : Real.log ((101987:ℝ)/100000) < score 13 8 30) :
    ∃ m, HasStats 13013 8008 m ∧ 1/54 ≤ score 13013 8008 m := by
  obtain ⟨m,hm,hs⟩ := lower_family 1000
  have hp : (0:ℝ) < 30 := by norm_num
  have hl := log_power hm
  have he := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 100000/101987)
  rw [show (100000:ℝ)/101987 = (101987/100000:ℝ)⁻¹ by norm_num, Real.log_inv] at he
  have hu := Real.log_le_log hp (by norm_num : (30:ℝ) ≤ 2^5)
  rw [Real.log_pow] at hu
  refine ⟨m,hs,?_⟩
  unfold score at h ⊢
  norm_num at h hl hu ⊢
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

/-- Finite maximization with a connected witness and no increase in order. -/
theorem best {N : ℕ} (hN : 13013 ≤ N)
    (h : Real.log ((101987:ℝ)/100000) < score 13 8 30) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (u : ℕ),
      G.IsTree ∧ Fintype.card V ≤ N ∧ 0 < u ∧ MinSize G u ∧
      1/54 ≤ score (Fintype.card V) u (sols G u).card ∧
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
  obtain ⟨a,ha,hlo⟩ := seed h
  obtain ⟨⟨n,t,m⟩,hf,hmax⟩ := exists_max_image F (fun p => score p.1 p.2.1 p.2.2) ⟨_,mem ha hN⟩
  obtain ⟨V,iV,G,u,hg,hc,hu,ht,hn,_,he⟩ := tree_reduction (mem_filter.mp hf).2
  have hnn : n < N+1 := mem_range.mp (mem_product.mp (mem_filter.mp hf).1).1
  exact ⟨V,iV,G,u,⟨hc,hg⟩,hn.trans (Nat.le_of_lt_succ hnn),hu,ht,
    hlo.trans ((hmax _ (mem ha hN)).trans he),fun _ _ _ hs hn' => (hmax _ (mem hs hn')).trans he⟩

/-- A cut consumes at least one unit of the affine budget. -/
theorem budget {k : ℕ} {z : ℝ} (hk : 0 < k) (hl : 1/54 ≤ z) (hz : z ≤ Real.log (9/5)/4)
    (hsmall : ∀ n t m, HasStats n t m → n ≤ 1500*(3*k+8) → score n t m ≤ z)
    {n t m} (hs : HasStats n t m) (ht : k+2 ≤ t) :
    (k:ℝ) * (t * (score n t m - z)) ≤ 10 * ((t:ℝ) - 2 - k) := by
  induction t using Nat.strong_induction_on generalizing n m with
  | ind t ih =>
    have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
    rcases le_or_gt (score n t m) z with h | h
    · have ht' : (k:ℝ)+2 ≤ t := by exact_mod_cast ht
      exact le_trans (mul_nonpos_of_nonneg_of_nonpos hk'.le
        (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr h))) (by linarith)
    have high := hl.trans h.le
    have large : 3*((k+2)+1) ≤ t := by
      by_contra! hlt
      exact h.not_ge (hsmall _ _ _ hs ((compact hs high).2.trans
        (Nat.mul_le_mul_left 1500 (by omega))))
    obtain ⟨u,w,i,j,a,b,ha,hb,hi,hj,he,hm⟩ := divide hs (by omega : 0 < k+2) large
    have ht' : i+j ≤ t+2 := by omega
    have h₁ := ih i (by omega) ha hi
    have h₂ := ih j (by omega) hb hj
    have h₃ := mul_le_mul_of_nonneg_left (cut_loss hs ha hb high hz he hm) hk'.le
    have h₄ : (i:ℝ)+j ≤ t+2 := by exact_mod_cast ht'
    linarith only [h₁,h₂,h₃,h₄]

theorem finite_upper {k : ℕ} {z : ℝ} (hk : 0 < k) (hl : 1/54 ≤ z) (hz : z ≤ Real.log (9/5)/4)
    (hsmall : ∀ n t m, HasStats n t m → n ≤ 1500*(3*k+8) → score n t m ≤ z) :
    L ≤ z + 10/k := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  obtain ⟨a,ha,_⟩ := positive_example
  apply csSup_le (show values.Nonempty from ⟨_,19,12,a,ha,rfl⟩)
  rintro _ ⟨n,t,m,hs,rfl⟩
  rcases le_or_gt (score n t m) z with h | h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  have ht : k+2 ≤ t := by
    by_contra! hlt
    exact h.not_ge (hsmall _ _ _ hs ((compact hs (hl.trans h.le)).2.trans
      (Nat.mul_le_mul_left 1500 (by omega))))
  have hb := budget hk hl hz hsmall hs ht
  rw [← sub_le_iff_le_add',le_div_iff₀ hp]
  apply le_of_mul_le_mul_left _ (show 0 < (t:ℝ) by exact_mod_cast hs.facts.1)
  linarith only [hb,hp]

end Sep
end Forest
