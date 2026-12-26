module

public import Forest.Bridge

@[expose] public section

/-!
# Attaching several copies at one vertex

Each added copy can use an arbitrary set of the correct size dominating all
vertices other than the attachment point. The same selected vertex of the
first copy supplies all the missing adjacencies.
-/

noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Forest
open Glue

variable {V : Type} [Fintype V] {G : SimpleGraph V} {t : ℕ} {P : Finset V} {b : V}

/-- Total domination is required at all vertices except possibly `b`. -/
def relaxed (G : SimpleGraph V) (t : ℕ) (b : V) : Finset (Finset V) :=
  univ.filter fun D => D.card = t ∧ ∀ x, x ≠ b → ∃ y ∈ D, G.Adj x y

@[simp] theorem mem_relaxed {D : Finset V} :
    D ∈ relaxed G t b ↔ D.card = t ∧ ∀ x, x ≠ b → ∃ y ∈ D, G.Adj x y := by
  simp [relaxed]

lemma sols_subset_relaxed (G : SimpleGraph V) (t : ℕ) (b : V) : sols G t ⊆ relaxed G t b := by
  intro D h
  obtain ⟨hd, cd⟩ := mem_sols.mp h
  exact mem_relaxed.mpr ⟨cd, fun x _ => hd x⟩

/-- A set missing exactly one vertex gives strict enlargement of the relaxed family. -/
lemma relaxed_strict (hh : ∃ D : Finset V, D.card = t ∧
    (∀ x, x ≠ b → ∃ y ∈ D, G.Adj x y) ∧ (∀ y ∈ D, ¬ G.Adj b y)) :
    (sols G t).card < (relaxed G t b).card := by
  obtain ⟨D, cd, hd, miss⟩ := hh
  refine card_lt_card ⟨sols_subset_relaxed .., ?_⟩
  intro h
  obtain ⟨y, hy, adj⟩ := (mem_sols.mp (h (mem_relaxed.mpr ⟨cd, hd⟩))).1 b
  exact miss y hy adj

/-- Size-`t` dominating sets containing the selected central vertex. -/
def rooted (G : SimpleGraph V) (t : ℕ) (a : V) :=
  (sols G t).filter fun D => a ∈ D

lemma mem_rooted {D : Finset V} {a : V} :
    D ∈ rooted G t a ↔ D ∈ sols G t ∧ a ∈ D := mem_filter

lemma rooted_step {W : Type} [Fintype W] (H : SimpleGraph W) (u : ℕ) (a : W) :
    (rooted H u a).card * (relaxed G t b).card ≤
      (rooted (joined H G a b) (u + t) (.inl a)).card := by
  let pairs := ((rooted H u a) ×ˢ (relaxed G t b)).map Finset.sumEquiv.symm.toEmbedding
  have hs : pairs ⊆ rooted (joined H G a b) (u + t) (.inl a) := by
    intro F hF
    obtain ⟨⟨A, B⟩, hab, rfl⟩ := mem_map.mp hF
    obtain ⟨hA, ha⟩ := mem_rooted.mp (mem_product.mp hab).1
    obtain ⟨cb, hb⟩ := mem_relaxed.mp (mem_product.mp hab).2
    exact mem_rooted.mpr ⟨joined_extra hA ha cb hb, inl_mem_disjSum.mpr ha⟩
  simpa [pairs] using card_le_card hs

/-- The marked vertex remains outside the packing at each extension. -/
lemma rooted_fan (hg : G.IsAcyclic) (hp : Pack G P) (hc : P.card = t)
    (hn : b ∉ P) (hm : 1 < (sols G t).card) (k : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (Q : Finset W) (a : W),
      H.IsAcyclic ∧ (G.Connected → H.Connected) ∧ Fintype.card W = (k+1) * Fintype.card V ∧
      Pack H Q ∧ Q.card = (k+1)*t ∧ a ∉ Q ∧
      (relaxed G t b).card ^ k ≤ (rooted H ((k+1)*t) a).card := by
  induction k with
  | zero =>
    obtain ⟨D, hD, a, ha, hap⟩ := outside_solution hc hm
    refine ⟨V, inferInstance, G, P, a, hg, id, by simp, hp, by simpa using hc, hap, ?_⟩
    rw [pow_zero, zero_add, one_mul]
    exact card_pos.mpr ⟨D, mem_rooted.mpr ⟨hD, ha⟩⟩
  | succ k ih =>
    obtain ⟨W, iW, H, Q, a, hh, hconn, cn, hq, cq, hna, count⟩ := ih
    refine ⟨W ⊕ V, inferInstance, joined H G a b, Q.disjSum P, .inl a,
      joined_acyclic hh hg a b, fun c => joined_connected a b (hconn c) c,
      ?_, joined_pack hq hp hna hn, ?_, by simpa using hna, ?_⟩
    · rw [Fintype.card_sum, cn, Nat.succ_mul (k+1)]
    · rw [card_disjSum, cq, hc, Nat.succ_mul (k+1)]
    · rw [pow_succ, Nat.succ_mul]
      exact (Nat.mul_le_mul_right _ count).trans (rooted_step H ((k+1)*t) a)

/-- A fan of `k` added copies has the original density of domination, and a tree input
yields a tree. -/
theorem fan_witness (hg : G.IsAcyclic) (hp : Pack G P) (hc : P.card = t)
    (hn : b ∉ P) (hm : 1 < (sols G t).card) (k : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W),
      H.IsAcyclic ∧ (G.Connected → H.Connected) ∧ Fintype.card W = (k+1) * Fintype.card V ∧
      MinSize H ((k+1)*t) ∧ (relaxed G t b).card ^ k ≤ (sols H ((k+1)*t)).card := by
  obtain ⟨W, iW, H, Q, a, hh, hconn, cn, hq, cq, _, count⟩ := rooted_fan hg hp hc hn hm k
  have hc' : (relaxed G t b).card ^ k ≤ (sols H ((k+1)*t)).card :=
    count.trans (card_le_card (filter_subset ..))
  have pos : 0 < (relaxed G t b).card :=
    (Nat.zero_lt_one.trans hm).trans_le (card_le_card (sols_subset_relaxed ..))
  obtain ⟨D, hD⟩ := card_pos.mp ((pow_pos pos k).trans_le hc')
  refine ⟨W, iW, H, hh, hconn, cn, ⟨⟨D, mem_sols.mp hD⟩, ?_⟩, hc'⟩
  intro E hE
  exact cq ▸ packing_bound hq hE

/-- Attainable counts from repeated use of the same central vertex. -/
theorem fan (hg : G.IsAcyclic) (ht0 : 0 < t) (hp : Pack G P) (hc : P.card = t)
    (hn : b ∉ P) (hm : 1 < (sols G t).card) (k : ℕ) :
    ∃ m', (relaxed G t b).card ^ k ≤ m' ∧
      HasStats ((k+1)*Fintype.card V) ((k+1)*t) m' := by
  obtain ⟨W, iW, H, hh, _, cn, hmin, count⟩ := fan_witness hg hp hc hn hm k
  exact ⟨_, count, W, iW, H, hh, cn, Nat.mul_pos (Nat.succ_pos k) ht0, hmin, rfl⟩

end Forest
