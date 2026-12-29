module

public import Sharp.Weight
public import Sharp.Branch
public import Sharp.Surplus
public import Sharp.Threshold

@[expose] public section

/-! A two-sided inverse-order bound for the finite maximum. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Forest.Sharp

/-- This uniform constant is chosen for the proof of the order, not for numerical work. -/
def saving (d : ℕ) : ℝ := (1 / (1000000:ℝ)^2) ^ (d : ℝ)

theorem saving_eq (d : ℕ) : saving d = (1 / (1000000:ℝ)^2) ^ d :=
  Real.rpow_natCast _ _

theorem saving_pos (d : ℕ) : 0 < saving d :=
  Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 1/1000000^2) _

theorem saving_anti {d e : ℕ} (h : d ≤ e) : saving e ≤ saving d :=
  by rw [saving_eq, saving_eq]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h

def gapConstant := saving 3000000

theorem gap_pos : 0 < gapConstant := saving_pos 3000000

theorem uniform_gain {V : Type} [Fintype V] {G : SimpleGraph V} {t : ℕ} {P : Finset V}
    (hg : G.IsAcyclic) (ht : MinSize G t) (ht0 : 0 < t) (hp : Pack G P) (hc : P.card = t)
    (h : 1/54 ≤ score (Fintype.card V) t (sols G t).card) :
    ∃ b ∉ P, (block G b).card ≤ 3000000 ∧
      gapConstant ≤ Real.log ((relaxed G t b).card:ℝ) - Real.log ((sols G t).card:ℝ) := by
  have hs : HasStats (Fintype.card V) t (sols G t).card := ⟨V,_,G,hg,rfl,ht0,ht,rfl⟩
  have hk : (2:ℝ) ≤ 1000000 := by norm_num
  have hn := (Sep.compact hs h).2
  have hw := weighted ht hp hc hk
  let C := popular G t 1000000
  have hm := many_uncovered ht hp hc (show uncovered G P C ⊆ P from filter_subset _ _) hs h hw
  have hc' : C.card + (uncovered G P C).card ≤ t := popular_card ht hp hc hk
  have hcore : core G t ⊆ C := by
    intro y hy
    have he : (sols G t).filter (fun D => y ∉ D) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro D hd hnot
      exact hnot ((mem_filter.mp hy).2 D hd)
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simpa [misses,he] using (feasible ht).2
  obtain ⟨b,hb,hd,hu⟩ := small_exception (D := 3000000) hg ht hp hcore (by omega)
  have hfrac : saving (block G b).card ≤
      Real.log ((relaxed G t b).card : ℝ) - Real.log ((sols G t).card : ℝ) :=
    by rw [saving_eq]; exact fraction hg ht hp hc hb hk hu
  exact ⟨b,hb,hd,(saving_anti hd).trans hfrac⟩

/-- A bound uniform over all forests above the fixed level, without a count parameter. -/
theorem pointwise {n t m : ℕ} (hs : HasStats n t m) (high : 1/54 ≤ score n t m) :
    gapConstant / (t:ℝ) ≤ L - score n t m := by
  have hmult := multiple hs.facts.1 hs.facts.2.1 hs.facts.2.2 (by linarith)
  obtain ⟨V,i,G,hg,rfl,ht0,ht,rfl⟩ := hs
  obtain ⟨P,hp,hc⟩ := exists_pack hg ht
  obtain ⟨b,hb,_,hgain⟩ := uniform_gain hg ht ht0 hp hc high
  have hR := relaxed_bound hg ht0 hp hc hb hmult
  have he := div_le_div_of_nonneg_right hgain (Nat.cast_nonneg (α := ℝ) t)
  rw [sub_div] at he
  unfold score at hR ⊢
  linarith only [he,hR]

/-- Quantify over every finite maximizer, including ties. -/
theorem rate_of_max {N n t m : ℕ} (hN : 33000 ≤ N) (hs : HasStats n t m) (hn : n ≤ N)
    (hmax : ∀ i j a, HasStats i j a → i ≤ N → score i j a ≤ score n t m) :
    gapConstant / (N:ℝ) ≤ L - score n t m ∧ L - score n t m ≤ 90000 / (N:ℝ) := by
  obtain ⟨a,ha,hseed⟩ := Sep.seed lower.1
  have hl := hseed.trans (hmax _ _ _ ha (by omega))
  have ht : 0 < (t:ℝ) := by exact_mod_cast hs.facts.1
  have htn : (t:ℝ) ≤ N := by exact_mod_cast hs.facts.2.1.trans hn
  refine ⟨(div_le_div_of_nonneg_left gap_pos.le ht htn).trans (pointwise hs hl),?_⟩
  let k := (N - 12000) / 4500
  have hk : 0 < k := by unfold k; omega
  have hsize : 1500 * (3*k+8) ≤ N := by unfold k; omega
  have he := Sep.finite_upper hk hl (cap hs) (fun i j a ha hi => hmax i j a ha (hi.trans hsize))
  have hn' : (N:ℝ) ≤ 9000*k := by
    exact_mod_cast (show N ≤ 9000*k by unfold k; omega)
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  refine le_trans (show L - score n t m ≤ 10 / (k:ℝ) by linarith only [he]) ?_
  rw [div_le_div_iff₀ hk' (ht.trans_le htn)]
  linarith only [hn']

/-- The maximum over forests is realized by a tree, and the error has order 1/N. -/
theorem sharp_rate {N : ℕ} (hN : 33000 ≤ N) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (u : ℕ),
      G.IsTree ∧ Fintype.card V ≤ N ∧ 0 < u ∧ MinSize G u ∧
      let z := score (Fintype.card V) u (sols G u).card
      (∀ i j a, HasStats i j a → i ≤ N → score i j a ≤ z) ∧
      0 < gapConstant ∧ gapConstant / (N:ℝ) ≤ L - z ∧ L - z ≤ 90000 / (N:ℝ) := by
  obtain ⟨V,i,G,u,hg,hn,hu,ht,_,hmax⟩ := Sep.best (N:=N) (by omega) lower.1
  have hs : HasStats (Fintype.card V) u (sols G u).card := ⟨V,i,G,hg.2,rfl,hu,ht,rfl⟩
  exact ⟨V,i,G,u,hg,hn,hu,ht,hmax,gap_pos,rate_of_max hN hs hn hmax⟩

end Forest.Sharp
