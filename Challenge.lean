module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Sum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Minimum total dominating sets in forests
Statements for https://doi.org/10.5281/zenodo.25757293.
The score is log λ. L is log S. See README.md for the paper correspondence. -/
@[expose] public section

-- Forest.Basic
section
noncomputable section
open Finset
open scoped Classical
namespace Forest
variable {V : Type} [Fintype V]
def Dom (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ x, ∃ y ∈ D, G.Adj x y
def Pack (G : SimpleGraph V) (P : Finset V) : Prop :=
  ∀ ⦃x⦄, x ∈ P → ∀ ⦃y⦄, y ∈ P → ∀ ⦃z⦄, G.Adj x z → G.Adj y z → x = y
def MinSize (G : SimpleGraph V) (t : ℕ) : Prop :=
  (∃ D : Finset V, Dom G D ∧ D.card = t) ∧ ∀ D : Finset V, Dom G D → t ≤ D.card
def sols (G : SimpleGraph V) (t : ℕ) : Finset (Finset V) :=
  univ.filter fun D => Dom G D ∧ D.card = t
theorem mem_sols {G : SimpleGraph V} {t : ℕ} {D : Finset V} :
    D ∈ sols G t ↔ Dom G D ∧ D.card = t := by sorry
def core (G : SimpleGraph V) (t : ℕ) : Finset V :=
  univ.filter fun x => ∀ D ∈ sols G t, x ∈ D
def free (G : SimpleGraph V) (t : ℕ) : Finset V :=
  univ.filter fun x => ∀ y ∈ core G t, ¬ G.Adj x y
def score (n t m : ℕ) : ℝ :=
  Real.log m / t - Real.log ((2 * (n : ℝ) - t) / t) / 2
def HasStats (n t m : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
    G.IsAcyclic ∧ Fintype.card V = n ∧ 0 < t ∧ MinSize G t ∧ (sols G t).card = m
end Forest
end
end

-- Forest.Packing
section
open Finset
open scoped Classical
namespace Forest
variable {V : Type} {G : SimpleGraph V}
theorem pack_le {P D : Finset V} (hp : Pack G P) (hd : Dom G D) :
    P.card ≤ D.card := by sorry
variable [Fintype V]
theorem exists_sparse (hg : G.IsAcyclic) (U : Finset V) (hu : U.Nonempty) :
    ∃ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, G.Adj x y → G.Adj x z → y = z := by sorry
theorem pivot (hg : G.IsAcyclic) (hne : ∀ x, ∃ y, G.Adj x y) (S : Finset V) (hs : S.Nonempty) : ∃ x ∈ S, ∃ y, G.Adj x y ∧ ∀ u ∈ S, ∀ z, G.Adj x z → G.Adj u z → G.Adj u y := by sorry
theorem pack_cover (hg : G.IsAcyclic) (hne : ∀ x, ∃ y, G.Adj x y) (S : Finset V) : ∃ P D : Finset V, P ⊆ S ∧ Pack G P ∧ D.card ≤ P.card ∧ ∀ x ∈ S, ∃ y ∈ D, G.Adj x y := by sorry
theorem exists_pack {t : ℕ} (hg : G.IsAcyclic) (ht : MinSize G t) :
    ∃ P : Finset V, Pack G P ∧ P.card = t := by sorry
end Forest
end

-- Forest.Counting
section
noncomputable section
open Finset
open scoped Classical
namespace Forest
variable {V : Type} [Fintype V] {G : SimpleGraph V} {t : ℕ} {P : Finset V}
def block (G : SimpleGraph V) (x : V) : Finset V := univ.filter (G.Adj x)
theorem mem_block {x y : V} : y ∈ block G x ↔ G.Adj x y := by sorry
theorem block_pos (ht : MinSize G t) (x : V) : 0 < (block G x).card := by sorry
theorem block_budget (ht : MinSize G t) (hp : Pack G P) (hc : P.card = t) {A : Finset V} (ha : A ⊆ P) : (∑ x ∈ A, (block G x).card) + t ≤ Fintype.card V + A.card := by sorry
theorem sols_le_prod_blocks (hp : Pack G P) (hc : P.card = t) :
    (sols G t).card ≤ ∏ x ∈ P ∩ free G t, (block G x).card := by sorry
theorem block_card_eq_degree [DecidableRel G.Adj] (x : V) :
    (block G x).card = G.degree x := by sorry
theorem degree_budget [DecidableRel G.Adj] (ht : MinSize G t) (hp : Pack G P) (hc : P.card = t) {A : Finset V} (ha : A ⊆ P) : (∑ x ∈ A, G.degree x) + t ≤ Fintype.card V + A.card := by sorry
theorem sum_degree_le {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} {P : Finset V} (ht : MinSize G t) (hp : Pack G P) (hc : P.card = t) : (∑ p ∈ P ∩ free G t, G.degree p) + (t - (P ∩ free G t).card) ≤ Fintype.card V := by sorry
omit [Fintype V] in
theorem log_le_sum_of_prod {A : Finset V} {d : V → ℕ} {m : ℕ} (hm : 0 < m) (hd : ∀ x ∈ A, 0 < d x) (hprod : m ≤ ∏ x ∈ A, d x) : Real.log m ≤ ∑ x ∈ A, Real.log (d x) := by sorry
theorem log_card_le_sum [DecidableRel G.Adj] (ht : MinSize G t) (hp : Pack G P) (hc : P.card = t) : Real.log (sols G t).card ≤ ∑ p ∈ P ∩ free G t, Real.log (G.degree p) := by sorry
omit [Fintype V] in
theorem score_le_zero_of_budget {A : Finset V} {d : V → ℕ} {n m : ℕ} (ht : 0 < t) (htn : t ≤ n) (hm : 0 < m) (hd : ∀ x ∈ A, 0 < d x) (hprod : m ≤ ∏ x ∈ A, d x) (hsum : (∑ x ∈ A, d x) + t ≤ n + A.card) (hsize : 2 * A.card ≤ t) : score n t m ≤ 0 := by sorry
theorem few_free (ht : MinSize G t) (ht0 : 0 < t) (hp : Pack G P) (hc : P.card = t) (h : 2 * (P ∩ free G t).card ≤ t) : score (Fintype.card V) t (sols G t).card ≤ 0 := by sorry
end Forest
end
end

-- Forest.EdgeCount
section
noncomputable section
open Finset
open scoped Classical
namespace Forest
variable {V : Type} [Fintype V] {G : SimpleGraph V} {P : Finset V} {t : ℕ}
theorem forest_degree_sum_gap (hg : G.IsAcyclic) (S : Finset V) (hs : S.Nonempty) :
    (∑ x ∈ S, (S.filter (G.Adj x)).card) + 2 ≤ 2 * S.card := by sorry
theorem forest_degree_sum (hg : G.IsAcyclic) (S : Finset V) (hs : S.Nonempty) :
    (∑ x ∈ S, (S.filter (G.Adj x)).card) < 2 * S.card := by sorry
omit [Fintype V] in
theorem adj_sum_swap (G : SimpleGraph V) (H Z : Finset V) :
    (∑ z ∈ Z, (H.filter (G.Adj z)).card) = ∑ y ∈ H, (Z.filter (G.Adj y)).card := by sorry
omit [Fintype V] in
theorem choose_neighbours {A B : Finset V} (hp : Pack G P) (ha : A ⊆ P)
    (h : ∀ x ∈ A, ∃ y ∈ B, G.Adj x y) : A.card ≤ B.card := by sorry
theorem free_no_core {x y : V} (hx : x ∈ free G t) (hy : y ∈ core G t) :
    ¬ G.Adj x y := by sorry
theorem not_free_core {x : V} (hx : x ∉ free G t) :
    ∃ y ∈ core G t, G.Adj x y := by sorry
theorem free_two_neighbours (ht : MinSize G t) {x : V} (hx : x ∈ free G t) :
    ∃ a b, G.Adj x a ∧ G.Adj x b ∧ a ≠ b := by sorry
theorem compare_outer_sets (hg : G.IsAcyclic) (W H Z : Finset V) (dwh : Disjoint W H) (dwz : Disjoint W Z) (dhz : Disjoint H Z) (hw : ∀ x ∈ W, ∃ a ∈ W ∪ H, ∃ b ∈ W ∪ H, G.Adj x a ∧ G.Adj x b ∧ a ≠ b) (hh : ∀ y ∈ H, (∃ x ∈ W, G.Adj y x) ∧ ∃ z ∈ Z, G.Adj y z) (hz : ∀ z ∈ Z, ∃ q ∈ Z, G.Adj z q) (hwne : W.Nonempty) : H.card < Z.card := by sorry
theorem core_add_free_le (ht : MinSize G t) (hp : Pack G P) :
    (core G t).card + (P ∩ free G t).card ≤ t := by sorry
theorem outside (hg : G.IsAcyclic) (ht : MinSize G t) (hp : Pack G P) (_hc : P.card = t)
    (hr : t < 2 * (P ∩ free G t).card) : ∃ b ∈ free G t, b ∉ P := by sorry
end Forest
end
end

-- Forest.Degrees
section
open Finset
open scoped Classical
namespace Forest
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {t : ℕ} {P : Finset V}
theorem noncore_adj {x y : V} (hx : x ∉ core G t) (hxy : G.Adj x y) :
    2 ≤ G.degree y := by sorry
theorem excess (hg : G.IsAcyclic) (Q : Finset V) (hne : Q.Nonempty) (hq : ∀ x ∈ Q, x ∉ core G t ∧ 2 ≤ G.degree x) : (∑ x ∈ Q, (G.degree x - 2)) + 2 ≤ (core G t).card := by sorry
theorem pruning (hg : G.IsAcyclic) (ht : MinSize G t) (hp : Pack G P) (_hc : P.card = t) : ∃ A : Finset V, A ⊆ P ∩ free G t ∧ A.card + (P ∩ free G t).card ≤ t ∧ (∑ x ∈ (P ∩ free G t) \ A, (G.degree x - 1)) ≤ t - 2 := by sorry
end Forest
end

-- Forest.Example
section
namespace Forest
open Finset
namespace DoubleHub
abbrev Vertex := Fin 19
def parent (x : Vertex) : Vertex :=
  if x = 4 ∨ x = 7 then 0
  else if x = 10 ∨ x = 13 ∨ x = 16 then 3
  else x - 1
def tree : SimpleGraph Vertex where
  Adj x y := (y < x ∧ parent x = y) ∨ (x < y ∧ parent y = x)
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun x h => (lt_irrefl x) (h.elim And.left And.left)⟩
instance : DecidableRel tree.Adj := fun x y => by unfold tree; dsimp; infer_instance
theorem acyclic : tree.IsAcyclic := by sorry
def packing : Finset Vertex := {1,2,5,6,8,9,11,12,14,15,17,18}
def owner (x : Vertex) : Vertex :=
  if x < 4 then if x = 0 ∨ x = 2 then 1 else 2
  else if x.val % 3 = 0 then x - 1 else x + 1
theorem packed : Pack tree packing := by sorry
def leftSide : Finset Vertex := {1,3,4,5,6,7,8,9}
def rightSide : Finset Vertex := {0,2,10,11,12,13,14,15,16,17,18}
def left : Finset (Finset Vertex) :=
  {{1,4,5,7,8}, {1,4,5,8,9}, {1,5,6,7,8}, {1,5,6,8,9},
   {3,4,5,7,8}, {3,4,5,8,9}, {3,5,6,7,8}}
def right : Finset (Finset Vertex) :=
  {{2,10,11,13,14,16,17}, {2,10,11,13,14,17,18}, {2,10,11,14,15,16,17},
   {2,10,11,14,15,17,18}, {2,11,12,13,14,16,17}, {2,11,12,13,14,17,18},
   {2,11,12,14,15,16,17}, {2,11,12,14,15,17,18}, {0,10,11,13,14,16,17},
   {0,10,11,13,14,17,18}, {0,10,11,14,15,16,17}, {0,10,11,14,15,17,18},
   {0,11,12,13,14,16,17}, {0,11,12,13,14,17,18}, {0,11,12,14,15,16,17}}
def leftDemands : Finset Vertex := {0,2,4,5,6,7,8,9}
theorem sides : Disjoint leftSide rightSide := by sorry
theorem left_ok : ∀ a ∈ left, a ⊆ leftSide ∧ a.card = 5 ∧
    ∀ x ∈ leftDemands, ∃ y ∈ a, tree.Adj x y := by sorry
theorem right_ok : ∀ b ∈ right, b ⊆ rightSide ∧ b.card = 7 ∧
    ∀ x : Vertex, x ∉ leftDemands → ∃ y ∈ b, tree.Adj x y := by sorry
theorem multiplicity : 105 ≤ (sols tree 12).card := by sorry
end DoubleHub
theorem example19 : ∃ m, HasStats 19 12 m ∧ 105 ≤ m := by sorry
end Forest
end

-- Forest.Hole
section
noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Forest
variable {V : Type} {G : SimpleGraph V} {b : V}
theorem branch_injective (hg : G.IsAcyclic) {y z : V} (hy : G.Adj b y) (hz : G.Adj b z) (he : (G.deleteIncidenceSet b).connectedComponentMk y = (G.deleteIncidenceSet b).connectedComponentMk z) : y = z := by sorry
def branchLabel (hg : G.IsAcyclic) (b y : V) :
    (G.deleteIncidenceSet b).ConnectedComponent :=
  (G.deleteIncidenceSet b).connectedComponentMk
    (if hg.coloringTwo y = hg.coloringTwo b then b else y)
theorem branchLabel_inj (hg : G.IsAcyclic) {y z : V} (hy : G.Adj b y) (hz : G.Adj b z) (he : branchLabel hg b y = branchLabel hg b z) : y = z := by sorry
theorem branchLabel_const (hg : G.IsAcyclic) {x y z : V} (hx : x ≠ b) (hy : G.Adj x y) (hz : G.Adj x z) : branchLabel hg b y = branchLabel hg b z := by sorry
variable [Fintype V] {t : ℕ} {P : Finset V}
theorem branch_solutions (hg : G.IsAcyclic) (ht : MinSize G t) (hb : b ∈ free G t) : ∀ c : (G.deleteIncidenceSet b).ConnectedComponent, ∃ D : ↥(sols G t), ∀ y, G.Adj b y → branchLabel hg b y = c → y ∉ D.val := by sorry
theorem selected_image (hp : Pack G P) (hc : P.card = t) (D : ↥(sols G t)) (f : V → V) (hf : ∀ x, f x ∈ D.val ∧ G.Adj x (f x)) : P.image f = D.val := by sorry
theorem single_hole {V : Type} [Fintype V] {G : SimpleGraph V} {t : ℕ} {P : Finset V} {b : V} (hg : G.IsAcyclic) (ht : MinSize G t) (hp : Pack G P) (hc : P.card = t) (hb : b ∈ free G t) (hn : b ∉ P) : ∃ D : Finset V, D.card = t ∧ (∀ x, x ≠ b → ∃ y ∈ D, G.Adj x y) ∧ (∀ y ∈ D, ¬G.Adj b y) := by sorry
end Forest
end
end

-- Forest.Bridge
section
noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Forest
namespace Glue
variable {V W : Type} {G : SimpleGraph V} {J : SimpleGraph W} {a : V} {b : W}
def copies (G : SimpleGraph V) (J : SimpleGraph W) : SimpleGraph (V ⊕ W) where
  Adj
    | .inl x, .inl y => G.Adj x y
    | .inr x, .inr y => J.Adj x y
    | _, _ => False
  symm := ⟨by rintro (x | x) (y | y) h <;> first | exact h.symm | exact h⟩
  loopless := ⟨by
    rintro (x | x) h
    · exact G.loopless.irrefl _ h
    · exact J.loopless.irrefl _ h⟩
lemma lift_reach {H : SimpleGraph W} {f : V → W} {x : V} {y : W} (step : ∀ u v, H.Adj (f u) v → ∃ w, v = f w ∧ G.Adj u w) (hr : H.Reachable (f x) y) : ∃ z, y = f z ∧ G.Reachable x z := by sorry
lemma copies_separate (G : SimpleGraph V) (J : SimpleGraph W) (a : V) (b : W) :
    ¬ (copies G J).Reachable (.inl a) (.inr b) := by sorry
lemma copies_acyclic (hg : G.IsAcyclic) (hj : J.IsAcyclic) : (copies G J).IsAcyclic := by sorry
def joined (G : SimpleGraph V) (J : SimpleGraph W) (a : V) (b : W) :=
  copies G J ⊔ edge (.inl a) (.inr b)
theorem joined_acyclic (hg : G.IsAcyclic) (hj : J.IsAcyclic) (a : V) (b : W) :
    (joined G J a b).IsAcyclic := by sorry
lemma joined_connected (a : V) (b : W) (hg : G.Connected) (hj : J.Connected) :
    (joined G J a b).Connected := by sorry
lemma joined_pack {P : Finset V} {Q : Finset W} (hp : Pack G P) (hq : Pack J Q) (ha : a ∉ P) (hb : b ∉ Q) : Pack (joined G J a b) (P.disjSum Q) := by sorry
lemma packing_bound {P D : Finset V} (hp : Pack G P) (hd : Dom G D) :
    P.card ≤ D.card := by sorry
variable [Fintype V] {t : ℕ}
lemma joined_solutions (a b : V) {D E : Finset V} (hD : D ∈ sols G t) (hE : E ∈ sols G t) : D.disjSum E ∈ sols (joined G G a b) (2 * t) := by sorry
lemma joined_extra [Fintype W] {u : ℕ} {D : Finset V} {E : Finset W} (hD : D ∈ sols G t) (ha : a ∈ D) (ce : E.card = u) (he : ∀ x, x ≠ b → ∃ y ∈ E, J.Adj x y) : D.disjSum E ∈ sols (joined G J a b) (t + u) := by sorry
lemma outside_solution {P : Finset V} (hc : P.card = t) (hm : 1 < (sols G t).card) :
    ∃ D ∈ sols G t, ∃ a ∈ D, a ∉ P := by sorry
end Glue
open Glue
variable {V : Type} [Fintype V] {G : SimpleGraph V} {t : ℕ} {b : V}
theorem bridge_witness {P : Finset V} (hg : G.IsAcyclic) (hp : Pack G P) (hc : P.card = t) (hn : b ∉ P) (hh : ∃ D : Finset V, D.card = t ∧ (∀ x, x ≠ b → ∃ y ∈ D, G.Adj x y) ∧ (∀ y ∈ D, ¬G.Adj b y)) (hm : 1 < (sols G t).card) : ∃ a ∉ P, ∃ H : SimpleGraph (V ⊕ V), H = joined G G a b ∧ H.IsAcyclic ∧ (G.Connected → H.Connected) ∧ MinSize H (2 * t) ∧ (sols G t).card ^ 2 < (sols H (2 * t)).card := by sorry
theorem bridge {P : Finset V} (hg : G.IsAcyclic) (ht0 : 0 < t) (hp : Pack G P) (hc : P.card = t) (hn : b ∉ P) (hh : ∃ D : Finset V, D.card = t ∧ (∀ x, x ≠ b → ∃ y ∈ D, G.Adj x y) ∧ (∀ y ∈ D, ¬G.Adj b y)) (hm : 1 < (sols G t).card) : ∃ m', (sols G t).card ^ 2 < m' ∧ HasStats (2 * Fintype.card V) (2 * t) m' := by sorry
end Forest
end
end

-- Forest.Fan
section
noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Forest
open Glue
variable {V : Type} [Fintype V] {G : SimpleGraph V} {t : ℕ} {P : Finset V} {b : V}
def relaxed (G : SimpleGraph V) (t : ℕ) (b : V) : Finset (Finset V) :=
  univ.filter fun D => D.card = t ∧ ∀ x, x ≠ b → ∃ y ∈ D, G.Adj x y
theorem mem_relaxed {D : Finset V} :
    D ∈ relaxed G t b ↔ D.card = t ∧ ∀ x, x ≠ b → ∃ y ∈ D, G.Adj x y := by sorry
lemma sols_subset_relaxed (G : SimpleGraph V) (t : ℕ) (b : V) : sols G t ⊆ relaxed G t b := by sorry
lemma relaxed_strict (hh : ∃ D : Finset V, D.card = t ∧ (∀ x, x ≠ b → ∃ y ∈ D, G.Adj x y) ∧ (∀ y ∈ D, ¬ G.Adj b y)) : (sols G t).card < (relaxed G t b).card := by sorry
def rooted (G : SimpleGraph V) (t : ℕ) (a : V) :=
  (sols G t).filter fun D => a ∈ D
lemma mem_rooted {D : Finset V} {a : V} :
    D ∈ rooted G t a ↔ D ∈ sols G t ∧ a ∈ D := by sorry
lemma rooted_step {W : Type} [Fintype W] (H : SimpleGraph W) (u : ℕ) (a : W) : (rooted H u a).card * (relaxed G t b).card ≤ (rooted (joined H G a b) (u + t) (.inl a)).card := by sorry
lemma rooted_fan (hg : G.IsAcyclic) (hp : Pack G P) (hc : P.card = t) (hn : b ∉ P) (hm : 1 < (sols G t).card) (k : ℕ) : ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (Q : Finset W) (a : W), H.IsAcyclic ∧ (G.Connected → H.Connected) ∧ Fintype.card W = (k+1) * Fintype.card V ∧ Pack H Q ∧ Q.card = (k+1)*t ∧ a ∉ Q ∧ (relaxed G t b).card ^ k ≤ (rooted H ((k+1)*t) a).card := by sorry
theorem fan_witness (hg : G.IsAcyclic) (hp : Pack G P) (hc : P.card = t) (hn : b ∉ P) (hm : 1 < (sols G t).card) (k : ℕ) : ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W), H.IsAcyclic ∧ (G.Connected → H.Connected) ∧ Fintype.card W = (k+1) * Fintype.card V ∧ MinSize H ((k+1)*t) ∧ (relaxed G t b).card ^ k ≤ (sols H ((k+1)*t)).card := by sorry
theorem fan (hg : G.IsAcyclic) (ht0 : 0 < t) (hp : Pack G P) (hc : P.card = t) (hn : b ∉ P) (hm : 1 < (sols G t).card) (k : ℕ) : ∃ m', (relaxed G t b).card ^ k ≤ m' ∧ HasStats ((k+1)*Fintype.card V) ((k+1)*t) m' := by sorry
end Forest
end
end

-- Forest.Mean
section
noncomputable section
open Finset
open scoped Classical
namespace Forest
theorem log_ratio_bound : 2 * Real.log (4 / 3) ≤ Real.log (9 / 5) := by sorry
theorem log_degree_step {u : ℝ} (hu : 3 ≤ u) : 4 * Real.log (u + 1) - 2 * Real.log (2 * (u + 1) - 1) ≤ 4 * Real.log u - 2 * Real.log (2 * u - 1) + Real.log (9 / 5) := by sorry
theorem log_degree_bound {d : ℕ} (hd : 0 < d) : 4 * Real.log d - 2 * Real.log (2 * (d : ℝ) - 1) ≤ ((d : ℝ) - 1) * Real.log (9 / 5) := by sorry
theorem sum_log_tangent {V : Type} {S : Finset V} {f : V → ℝ} {B : ℝ} (hb : 0 < B) (hf : ∀ x ∈ S, 0 < f x) : (∑ x ∈ S, Real.log (f x)) - S.card * Real.log B ≤ (∑ x ∈ S, f x) / B - S.card := by sorry
theorem mean_bound_budget {V : Type} {A R : Finset V} {d : V → ℕ} {n t m b : ℕ} (ht : 0 < t) (htn : t ≤ n) (hd : ∀ x ∈ R, 0 < d x) (ha : A ⊆ R) (hsize : A.card + R.card ≤ t) (hbudget : ∑ x ∈ R \ A, (d x - 1) ≤ b) (hsum : (∑ x ∈ R, d x) + (t - R.card) ≤ n) (hm : Real.log m ≤ ∑ x ∈ R, Real.log (d x)) : (t : ℝ) * score n t m ≤ (b : ℝ) * (Real.log (9 / 5) / 4) := by sorry
theorem mean_bound_strong {V : Type} {A R : Finset V} {d : V → ℕ} {n t m : ℕ} (ht : 0 < t) (htn : t ≤ n) (hd : ∀ x ∈ R, 0 < d x) (ha : A ⊆ R) (hsize : A.card + R.card ≤ t) (hbudget : ∑ x ∈ R \ A, (d x - 1) ≤ t - 2) (hsum : (∑ x ∈ R, d x) + (t - R.card) ≤ n) (hm : Real.log m ≤ ∑ x ∈ R, Real.log (d x)) : (t : ℝ) * score n t m ≤ ((t - 2 : ℕ) : ℝ) * (Real.log (9 / 5) / 4) := by sorry
theorem mean_bound {V : Type} {A R : Finset V} {d : V → ℕ} {n t m : ℕ} (ht : 0 < t) (htn : t ≤ n) (hd : ∀ x ∈ R, 0 < d x) (ha : A ⊆ R) (hsize : A.card + R.card ≤ t) (hbudget : ∑ x ∈ R \ A, (d x - 1) ≤ t) (hsum : (∑ x ∈ R, d x) + (t - R.card) ≤ n) (hm : Real.log m ≤ ∑ x ∈ R, Real.log (d x)) : score n t m ≤ Real.log (9 / 5) / 4 := by sorry
end Forest
end
end

-- Forest.Main
section
noncomputable section
open Finset Real
open scoped Classical
namespace Forest
variable {n t m : ℕ} {V : Type} [Fintype V] {G : SimpleGraph V}
theorem feasible (ht : MinSize G t) :
    t ≤ Fintype.card V ∧ 0 < (sols G t).card := by sorry
theorem HasStats.facts (hs : HasStats n t m) : 0 < t ∧ t ≤ n ∧ 0 < m := by sorry
def values : Set ℝ := {z | ∃ n t m, HasStats n t m ∧ score n t m = z}
def L : ℝ := sSup values
theorem upper (hs : HasStats n t m) :
    (t : ℝ) * score n t m ≤ ((t - 2 : ℕ) : ℝ) * (Real.log (9 / 5) / 4) := by sorry
theorem cap (hs : HasStats n t m) : score n t m ≤ Real.log (9 / 5) / 4 := by sorry
theorem bounded : Real.log (9 / 5) / 4 ∈ upperBounds values := by sorry
theorem score_le (hs : HasStats n t m) : score n t m ≤ L := by sorry
theorem positive_example : ∃ m, HasStats 19 12 m ∧ 0 < score 19 12 m := by sorry
theorem L_bounds : 0 < L ∧ L ≤ Real.log (9 / 5) / 4 := by sorry
theorem multiple (ht : 0 < t) (hn : t ≤ n) (hm : 0 < m) (hs : 0 < score n t m) :
    1 < m := by sorry
theorem doubling (ht : 0 < t) (hm : 0 < m) {j : ℕ} (hj : m^2 < j) :
    score n t m < score (2*n) (2*t) j := by sorry
theorem improve (hs : HasStats n t m) (h : 0 < score n t m) :
    ∃ j, HasStats (2*n) (2*t) j ∧ m^2 < j ∧ score n t m < score (2*n) (2*t) j := by sorry
theorem nonattainment (hs : HasStats n t m) : score n t m < L := by sorry
theorem normalized_supremum : IsLUB (Real.exp '' values) (Real.exp L) := by sorry
theorem normalized_nonattainment (hs : HasStats n t m) :
    Real.exp (score n t m) < Real.exp L := by sorry
theorem repeated_bound {r : ℕ} (ht : 0 < t) (hr : 0 < r) (h : ∀ k : ℕ, ∃ j, r ^ k ≤ j ∧ HasStats ((k+1)*n) ((k+1)*t) j) : score n t r ≤ L := by sorry
theorem gain {P : Finset V} {b : V} (hg : G.IsAcyclic) (ht0 : 0 < t) (ht : MinSize G t) (hp : Pack G P) (hc : P.card = t) (hn : b ∉ P) (hb : b ∈ free G t) (hm : 1 < (sols G t).card) : score (Fintype.card V) t (sols G t).card < score (Fintype.card V) t (relaxed G t b).card ∧ score (Fintype.card V) t (relaxed G t b).card ≤ L := by sorry
end Forest
end
end

-- Forest.Pins
section
noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Forest
namespace Sep
variable {V : Type} [Fintype V] {G : SimpleGraph V} {v : V} {t : ℕ}
variable {D : Finset V} {F : Finset (Finset V)}
def Family (F : Finset (Finset V)) (R : Finset V → Prop) (t : ℕ) :=
  F.Nonempty ∧ (∀ D ∈ F, R D ∧ D.card = t) ∧ ∀ D, R D → t ≤ D.card
theorem ordinary (hg : G.IsAcyclic) (ht : 0 < t) (h : Family F (Dom G) t) :
    ∃ m, HasStats (Fintype.card V) t m ∧ F.card ≤ m := by sorry
def leaf (G : SimpleGraph V) (v : V) := Glue.joined G (⊥ : SimpleGraph Unit) v ()
omit [Fintype V] in
lemma forest_leaf (hg : G.IsAcyclic) (v : V) : (leaf G v).IsAcyclic := by sorry
def liftF (D : Finset V) : Finset (V ⊕ Unit) :=
  D.map (Function.Embedding.inl)
def dropF (E : Finset (V ⊕ Unit)) : Finset V :=
  univ.filter fun x => Sum.inl x ∈ E
omit [Fintype V] in
lemma in_lift {x : V} : Sum.inl x ∈ liftF D ↔ x ∈ D := by sorry
omit [Fintype V] in
lemma out_lift : Sum.inr () ∉ liftF D := by sorry
lemma drop_lift : dropF (liftF D) = D := by sorry
omit [Fintype V] in
lemma size_lift : (liftF D).card = D.card := by sorry
lemma leaf_dom {E : Finset (V ⊕ Unit)} : Dom (leaf G v) E ↔ v ∈ dropF E ∧ ∀ x, (∃ y ∈ dropF E, G.Adj x y) ∨ (x = v ∧ Sum.inr () ∈ E) := by sorry
theorem force (hg : G.IsAcyclic) (ht : 0 < t) (h : Family F (fun D => v ∈ D ∧ Dom G D) t) : ∃ m, HasStats (Fintype.card V + 1) t m ∧ F.card ≤ m := by sorry
theorem waive (hg : G.IsAcyclic) (h : Family F (fun D => v ∈ D ∧ ∀ x, x ≠ v → ∃ y ∈ D, G.Adj x y) t) : ∃ m, HasStats (Fintype.card V + 2) (t+1) m ∧ F.card ≤ m := by sorry
end Sep
end Forest
end
end

-- Forest.Separator
section
noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Forest
namespace Sep
variable {V : Type} [Fintype V] {G : SimpleGraph V} {v : V} {A : Finset V}
def Closed (G : SimpleGraph V) (v : V) (A : Finset V) :=
  ∀ ⦃x y⦄, x ∈ A → y ∉ A → G.Adj x y → x = v ∨ y = v
lemma flip (h : Closed G v A) : Closed G v Aᶜ := by sorry
omit [Fintype V] in
lemma twig (hg : G.IsAcyclic) (h : Closed G v A) (hv : v ∉ A) (hne : A.Nonempty) : ∃ B ⊆ A, B.Nonempty ∧ Closed G v (A \ B) ∧ ∃ w ∈ B, Closed G w B := by sorry
lemma cut_sum (P A : Finset V) : (P ∩ A).card + (P ∩ Aᶜ).card = P.card := by sorry
theorem balanced (hg : G.IsAcyclic) (P : Finset V) (r : ℕ) (hr : 0 < r) (hsize : 3*r ≤ P.card) : ∃ (v : V) (A : Finset V), Closed G v A ∧ r ≤ (P ∩ A).card ∧ r ≤ (P ∩ Aᶜ).card := by sorry
end Sep
end Forest
end
end

-- Forest.Trace
section
noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Forest
namespace Sep
variable {V : Type} [Fintype V] {G : SimpleGraph V} {v : V} {t : ℕ}
variable {S T P : Finset V} {F : Finset (Finset V)} {f d : Prop}
def Side (G : SimpleGraph V) (v : V) (S : Finset V) (f d : Prop) (A : Finset V) :=
  A ⊆ S ∧ (f → v ∈ A) ∧ ∀ x ∈ S, x ≠ v ∨ d → ∃ y ∈ A, G.Adj x y
def liftSet (S : Finset V) (A : Finset ↥S) := A.map (Function.Embedding.subtype _)
omit [Fintype V] in
lemma restrict_family (h : Family F (Side G v S f d) t) : ∃ H : Finset (Finset ↥S), F.card = H.card ∧ Family H (fun A => Side G v S f d (liftSet S A)) t := by sorry
omit [Fintype V] in
lemma side_iff (A : Finset ↥S) : Side G v S f d (liftSet S A) ↔ (f → ∃ hv : v ∈ S, (⟨v,hv⟩ : ↥S) ∈ A) ∧ ∀ x : ↥S, x.val ≠ v ∨ d → ∃ y ∈ A, (G.induce (S : Set V)).Adj x y := by sorry
lemma congr_family {U : Type} {H : Finset (Finset U)} {R R' : Finset U → Prop}
    (h : Family H R t) (he : ∀ A, R A ↔ R' A) : Family H R' t := by sorry
omit [Fintype V] in
theorem plain_side (hg : G.IsAcyclic) (ht : 0 < t) (hd : v ∈ S → d) (h : Family F (Side G v S False d) t) : ∃ m, HasStats S.card t m ∧ F.card ≤ m := by sorry
omit [Fintype V] in
theorem pinned_side (hg : G.IsAcyclic) (ht : 0 < t) (hv : v ∈ S) (h : Family F (Side G v S True True) t) : ∃ m, HasStats (S.card+1) t m ∧ F.card ≤ m := by sorry
omit [Fintype V] in
theorem supplied_side (hg : G.IsAcyclic) (hv : v ∈ S) (h : Family F (Side G v S True False) t) : ∃ m, HasStats (S.card+2) (t+1) m ∧ F.card ≤ m := by sorry
omit [Fintype V] in
lemma weight {A : Finset V} (hp : Pack G P) (h : Side G v S f d A) :
    ((P ∩ S).erase v).card ≤ A.card := by sorry
theorem factor {e k : ℕ} (ht : MinSize G t) (hp : Pack G P) (hn : F.Nonempty) (hs : S ∪ T = univ) (hv : v ∈ S) (hw : k ≤ ((P ∩ S).erase v).card) (hw' : k ≤ ((P ∩ T).erase v).card) (hi : ∀ A B, Side G v S f True A → Side G v T f False B → (A ∩ B).card = e) (hf : ∀ D ∈ F, D.card = t ∧ Side G v S f True (D ∩ S) ∧ Side G v T f False (D ∩ T)) : ∃ i j L R, i+j = t+e ∧ k ≤ i ∧ k ≤ j ∧ Family L (Side G v S f True) i ∧ Family R (Side G v T f False) j ∧ F.card ≤ L.card * R.card := by sorry
end Sep
end Forest
end
end

-- Forest.Cut
section
noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Forest
namespace Sep
variable {V : Type} [Fintype V] {G : SimpleGraph V} {v : V} {t k : ℕ}
variable {P A S T : Finset V} {F : Finset (Finset V)}
lemma halve {U : Type} (E : Finset U) (p : U → Prop) :
    ∃ H ⊆ E, E.card ≤ 2*H.card ∧ ((∀ x ∈ H, p x) ∨ ∀ x ∈ H, ¬p x) := by sorry
def supplies (G : SimpleGraph V) (v : V) (S D : Finset V) := ∃ y ∈ D ∩ S, G.Adj v y
lemma orient (hg : G.IsAcyclic) (t : ℕ) (h : 3*(k+1) ≤ P.card) : ∃ v S F, v ∈ S ∧ Closed G v S ∧ k ≤ ((P ∩ S).erase v).card ∧ k ≤ ((P ∩ Sᶜ).erase v).card ∧ (sols G t).card ≤ 2*F.card ∧ F ⊆ sols G t ∧ ∀ D ∈ F, supplies G v S D := by sorry
theorem divide {n m : ℕ} (hs : HasStats n t m) (hk : 0 < k) (hl : 3*(k+1) ≤ t) : ∃ n₁ n₂ i j a b, HasStats n₁ i a ∧ HasStats n₂ j b ∧ k ≤ i ∧ k ≤ j ∧ ((n₁+n₂ = n ∧ i+j = t) ∨ (n₁+n₂ = n+4 ∧ i+j = t+2)) ∧ m ≤ 4*(a*b) := by sorry
end Sep
end Forest
end
end

-- Forest.Density
section
noncomputable section
open Finset
open scoped Classical
namespace Forest
variable {V : Type} {A R : Finset V} {d : V → ℕ} {n t m : ℕ}
theorem degree_tangent {S : Finset V} {y : ℝ} (hy : 0 < y) (hd : ∀ x ∈ S, 0 < d x) : (∑ x ∈ S, Real.log (d x)) - S.card * Real.log y ≤ (∑ x ∈ S, (d x : ℝ)) / y - S.card := by sorry
theorem density_sum_refined (ht : 0 < t) (htn : t ≤ n) (hd : ∀ x ∈ R, 0 < d x) (ha : A ⊆ R) (hsize : A.card + R.card ≤ t) (hsum : (∑ x ∈ R, d x) + (t - R.card) ≤ n) (hm : Real.log m ≤ ∑ x ∈ R, Real.log (d x)) : 2 * (t : ℝ) * score n t m ≤ ∑ x ∈ R \ A, (2 * (d x : ℝ) / Real.sqrt ((2 * (n : ℝ) - t) / t) - 1 - 1 / ((2 * (n : ℝ) - t) / t)) := by sorry
theorem density_sum (ht : 0 < t) (htn : t ≤ n) (hd : ∀ x ∈ R, 0 < d x) (ha : A ⊆ R) (hsize : A.card + R.card ≤ t) (hsum : (∑ x ∈ R, d x) + (t - R.card) ≤ n) (hm : Real.log m ≤ ∑ x ∈ R, Real.log (d x)) : 2 * (t : ℝ) * score n t m ≤ ∑ x ∈ R \ A, (2 * (d x : ℝ) / Real.sqrt ((2 * (n : ℝ) - t) / t) - 1) := by sorry
theorem density_bound (ht : 0 < t) (htn : t ≤ n) (hd : ∀ x ∈ R, 0 < d x) (ha : A ⊆ R) (hsize : A.card + R.card ≤ t) (hbudget : ∑ x ∈ R \ A, (d x - 1) ≤ t - 2) (hsum : (∑ x ∈ R, d x) + (t - R.card) ≤ n) (hm : Real.log m ≤ ∑ x ∈ R, Real.log (d x)) : score n t m ≤ 2 / Real.sqrt ((2 * (n : ℝ) - t) / t) := by sorry
theorem density_positive (ht : 0 < t) (htn : t ≤ n) (hd : ∀ x ∈ R, 0 < d x) (ha : A ⊆ R) (hsize : A.card + R.card ≤ t) (hbudget : ∑ x ∈ R \ A, (d x - 1) ≤ t - 2) (hsum : (∑ x ∈ R, d x) + (t - R.card) ≤ n) (hm : Real.log m ≤ ∑ x ∈ R, Real.log (d x)) (hpos : 0 < score n t m) : (2 * (n : ℝ) - t) / t < 4 * (t : ℝ) ^ 2 := by sorry
theorem density_sharp (ht : 0 < t) (htn : t ≤ n) (hd : ∀ x ∈ R, 0 < d x) (ha : A ⊆ R) (hsize : A.card + R.card ≤ t) (hbudget : ∑ x ∈ R \ A, (d x - 1) ≤ t - 2) (hsum : (∑ x ∈ R, d x) + (t - R.card) ≤ n) (hm : Real.log m ≤ ∑ x ∈ R, Real.log (d x)) : score n t m ≤ 1 / Real.sqrt ((2 * (n : ℝ) - t) / t) := by sorry
end Forest
end
end

-- Forest.Escape
section
noncomputable section
open Finset Real
open scoped Classical
namespace Forest
variable {n t m : ℕ}
theorem density (hs : HasStats n t m) : score n t m ≤ 1 / Real.sqrt ((2 * (n:ℝ) - t) / t) ∧ (0 < score n t m → (2 * (n:ℝ) - t) / t < 4 * (t:ℝ)^2) := by sorry
theorem finite_bounds {K : ℕ} (hs : HasStats n t m) (ht : t ≤ K) (h : 0 < score n t m) :
    n ≤ (4*K^2+1)*K ∧ m ≤ 2^n := by sorry
theorem escape (K : ℕ) : ∃ c : ℝ, c < L ∧
    ∀ n t m, HasStats n t m → c < score n t m → K < t := by sorry
end Forest
end
end

-- Forest.Loss
section
noncomputable section
open Real
namespace Forest
namespace Sep
variable {n t m i j a b u w : ℕ} {z r : ℝ}
theorem compact (hs : HasStats n t m) (h : 1/54 ≤ score n t m) :
    (2 * (n:ℝ) - t) / t ≤ 2916 ∧ n ≤ 1500*t := by sorry
lemma cost (hl : 1 ≤ r) (hu : r ≤ 2916) (hz : z ≤ Real.log (9/5)/4) :
    Real.log 4 + 2*z + Real.log r - 1 + 3/r ≤ 10 := by sorry
lemma tangent (hs : HasStats n t m) (hr : 0 < r) (z : ℝ) : Real.log m ≤ t * (score n t m - z) + (z + Real.log r / 2) * t + ((2 * (n:ℝ) - t) / r - t) / 2 := by sorry
theorem cut_loss (hs : HasStats n t m) (ha : HasStats u i a) (hb : HasStats w j b) (h : 1/54 ≤ score n t m) (hz : z ≤ Real.log (9/5)/4) (he : (u+w = n ∧ i+j = t) ∨ (u+w = n+4 ∧ i+j = t+2)) (hm : m ≤ 4*(a*b)) : t * (score n t m - z) ≤ i * (score u i a - z) + j * (score w j b - z) + 10 := by sorry
end Sep
end Forest
end
end

-- Forest.Components
section
noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Forest
namespace Split
variable {V : Type} {G : SimpleGraph V} {S : Set V} {t : ℕ}
def cut (S : Set V) (D : Finset V) : Finset S :=
  D.subtype (· ∈ S)
lemma mem_cut {x : S} {D : Finset V} : x ∈ cut S D ↔ x.val ∈ D := by sorry
lemma cut_card (S : Set V) (D : Finset V) :
    (cut S D).card + (cut Sᶜ D).card = D.card := by sorry
def combine (S : Set V) (A : Finset S) (B : Finset ↥(Sᶜ : Set V)) : Finset V :=
  A.map (Function.Embedding.subtype _) ∪ B.map (Function.Embedding.subtype _)
lemma combine_card (A : Finset S) (B : Finset ↥(Sᶜ : Set V)) :
    (combine S A B).card = A.card + B.card := by sorry
lemma cut_combine (A : Finset S) (B : Finset ↥(Sᶜ : Set V)) :
    cut S (combine S A B) = A ∧ cut Sᶜ (combine S A B) = B := by sorry
lemma combine_cut (S : Set V) (D : Finset V) :
    combine S (cut S D) (cut Sᶜ D) = D := by sorry
lemma combine_dom {A : Finset S} {B : Finset ↥(Sᶜ : Set V)} (ha : Dom (G.induce S) A)
    (hb : Dom (G.induce Sᶜ) B) : Dom G (combine S A B) := by sorry
lemma cut_dom {D : Finset V} (hd : Dom G D)
    (cl : ∀ x y, G.Adj x y → x ∈ S → y ∈ S) : Dom (G.induce S) (cut S D) := by sorry
lemma split_min (ht : MinSize G t) (cl : ∀ x y, G.Adj x y → (x ∈ S ↔ y ∈ S)) :
    ∃ i j, i + j = t ∧ MinSize (G.induce S) i ∧ MinSize (G.induce Sᶜ) j := by sorry
variable [Fintype V]
theorem count_product {i j : ℕ} (cl : ∀ x y, G.Adj x y → (x ∈ S ↔ y ∈ S)) (hi : MinSize (G.induce S) i) (hj : MinSize (G.induce Sᶜ) j) : (sols G (i+j)).card = (sols (G.induce S) i).card * (sols (G.induce Sᶜ) j).card := by sorry
lemma positive_size {V : Type} {G : SimpleGraph V} {i : ℕ} (hi : MinSize G i)
    (x : V) : 0 < i := by sorry
lemma reduce_size (hg : G.IsAcyclic) (ht : MinSize G t) (ht0 : 0 < t) (hd : ¬ G.Connected) : ∃ n₁ n₂ i j a b, HasStats n₁ i a ∧ HasStats n₂ j b ∧ n₁ + n₂ = Fintype.card V ∧ i + j = t ∧ a*b = (sols G t).card := by sorry
lemma tangent {n i a : ℕ} {z r : ℝ} (hi : 0 < i) (hn : i ≤ n) (hr : 0 < r) (hs : score n i a < z) : Real.log a < (z + Real.log r / 2) * i + ((2 * (n : ℝ) - i) / r - i) / 2 := by sorry
theorem score_product {n₁ n₂ i j a b : ℕ} (h₁ : HasStats n₁ i a) (h₂ : HasStats n₂ j b) :
    score (n₁+n₂) (i+j) (a*b) ≤ max (score n₁ i a) (score n₂ j b) := by sorry
end Split
theorem tree_reduction {n t m : ℕ} (hs : HasStats n t m) : ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (u : ℕ), G.IsAcyclic ∧ G.Connected ∧ 0 < u ∧ MinSize G u ∧ Fintype.card V ≤ n ∧ u ≤ t ∧ score n t m ≤ score (Fintype.card V) u (sols G u).card := by sorry
def treeValues : Set ℝ :=
  {z | ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (u : ℕ),
    G.IsAcyclic ∧ G.Connected ∧ 0 < u ∧ MinSize G u ∧
    score (Fintype.card V) u (sols G u).card = z}
theorem normalized_tree_supremum : IsLUB (Real.exp '' treeValues) (Real.exp L) := by sorry
end Forest
end
end

-- Forest.Lower
section
namespace Forest
open Finset
namespace FourLeg
abbrev Vertex := Fin 13
def parent (x : Vertex) : Vertex :=
  if x = 4 ∨ x = 7 ∨ x = 10 then 0
  else x - 1
def tree : SimpleGraph Vertex where
  Adj x y := (y < x ∧ parent x = y) ∨ (x < y ∧ parent y = x)
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun x h => (lt_irrefl x) (h.elim And.left And.left)⟩
instance : DecidableRel tree.Adj := fun x y => by unfold tree; dsimp; infer_instance
theorem acyclic : tree.IsAcyclic := by sorry
theorem connected : tree.Connected := by sorry
theorem two_forced (D : Finset Vertex) (hd : D ∈ sols tree 8) : 2 ∈ D := by sorry
theorem forced : (2 : Vertex) ∈ core tree 8 := by sorry
theorem marked_not_free : (3 : Vertex) ∉ free tree 8 := by sorry
def packing : Finset Vertex := {1,2,5,6,8,9,11,12}
def owner (x : Vertex) : Vertex :=
  if x < 4 then if x = 0 ∨ x = 2 then 1 else 2
  else if x.val % 3 = 0 then x - 1 else x + 1
theorem packed : Pack tree packing := by sorry
def choices : Finset (Finset Vertex) :=
  {{1,4,5,7,8,10,11}, {1,4,5,7,8,11,12}, {1,4,5,8,9,10,11},
   {1,4,5,8,9,11,12}, {1,5,6,7,8,10,11}, {1,5,6,7,8,11,12},
   {1,5,6,8,9,10,11}, {1,5,6,8,9,11,12}, {3,4,5,7,8,10,11},
   {3,4,5,7,8,11,12}, {3,4,5,8,9,10,11}, {3,4,5,8,9,11,12},
   {3,5,6,7,8,10,11}, {3,5,6,7,8,11,12}, {3,5,6,8,9,10,11}}
theorem valid : ∀ a ∈ choices, 0 ∉ a ∧ 2 ∉ a ∧ a.card = 7 ∧
    ∀ x : Vertex, x ≠ 1 → x ≠ 3 → ∃ y ∈ a, tree.Adj x y := by sorry
theorem decomposition {D : Finset Vertex} (hd : D ∈ relaxed tree 8 3) :
    ∃ a ∈ choices, ∃ b ∈ ({0,2} : Finset Vertex), insert b a = D := by sorry
def family (S : Finset Vertex) : Finset (Finset Vertex) :=
  (choices ×ˢ S).image fun pair => insert pair.2 pair.1
theorem family_count (S : Finset Vertex) (hs : S ⊆ {0,2}) :
    (family S).card = 15 * S.card := by sorry
theorem admissible {a : Finset Vertex} {b : Vertex} (ha : a ∈ choices)
    (hb : b ∈ ({0,2} : Finset Vertex)) : insert b a ∈ relaxed tree 8 3 := by sorry
theorem relaxed_count : (relaxed tree 8 3).card = 30 := by sorry
theorem ordinary_count : (sols tree 8).card = 15 := by sorry
theorem multiplicity : 30 ≤ (relaxed tree 8 3).card := by sorry
theorem ordinary : 1 < (sols tree 8).card := by sorry
theorem minimum : MinSize tree 8 := by sorry
end FourLeg
theorem lower_trees (k : ℕ) : ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W), H.IsTree ∧ Fintype.card W = (k+1)*13 ∧ MinSize H ((k+1)*8) ∧ 30^k ≤ (sols H ((k+1)*8)).card := by sorry
theorem lower_family (k : ℕ) : ∃ j, 30^k ≤ j ∧ HasStats ((k+1)*13) ((k+1)*8) j := by sorry
end Forest
end

-- Forest.Finite
section
noncomputable section
open Real Finset SimpleGraph
open scoped Classical
namespace Forest
namespace Sep
lemma log_power {b k : ℕ} (h : 30^k ≤ b) : (k:ℝ)*Real.log 30 ≤ Real.log b := by sorry
theorem seed (h : Real.log ((101987:ℝ)/100000) < score 13 8 30) :
    ∃ m, HasStats 13013 8008 m ∧ 1/54 ≤ score 13013 8008 m := by sorry
theorem best {N : ℕ} (hN : 13013 ≤ N) (h : Real.log ((101987:ℝ)/100000) < score 13 8 30) : ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (u : ℕ), G.IsTree ∧ Fintype.card V ≤ N ∧ 0 < u ∧ MinSize G u ∧ 1/54 ≤ score (Fintype.card V) u (sols G u).card ∧ ∀ n t m, HasStats n t m → n ≤ N → score n t m ≤ score (Fintype.card V) u (sols G u).card := by sorry
theorem budget {k : ℕ} {z : ℝ} (hk : 0 < k) (hl : 1/54 ≤ z) (hz : z ≤ Real.log (9/5)/4) (hsmall : ∀ n t m, HasStats n t m → n ≤ 1500*(3*k+8) → score n t m ≤ z) {n t m} (hs : HasStats n t m) (ht : k+2 ≤ t) : (k:ℝ) * (t * (score n t m - z)) ≤ 10 * ((t:ℝ) - 2 - k) := by sorry
theorem finite_upper {k : ℕ} {z : ℝ} (hk : 0 < k) (hl : 1/54 ≤ z) (hz : z ≤ Real.log (9/5)/4) (hsmall : ∀ n t m, HasStats n t m → n ≤ 1500*(3*k+8) → score n t m ≤ z) : L ≤ z + 10/k := by sorry
end Sep
end Forest
end
end

-- Forest
section
noncomputable section
open Real
open scoped Classical
namespace Forest
variable {n t m : ℕ}
theorem normalize (ht : 0 < t) (hn : t ≤ n) (hm : 0 < m) : Real.exp (score n t m) = (m : ℝ) ^ (1 / (t:ℝ)) / Real.sqrt ((2 * (n:ℝ) - t) / t) := by sorry
theorem lower : Real.log ((101987:ℝ)/100000) < score 13 8 30 ∧ score 13 8 30 ≤ L := by sorry
theorem endpoints : (101987:ℝ) / 100000 < 30 ^ ((1:ℝ) / 8) * 2 / 3 ∧ 30 ^ ((1:ℝ) / 8) * 2 / 3 ≤ Real.exp L ∧ Real.exp L ≤ (9 / 5 : ℝ) ^ ((1:ℝ) / 4) := by sorry
theorem relaxed_bound {V : Type} [Fintype V] {G : SimpleGraph V} {P : Finset V} {b : V} (hg : G.IsAcyclic) (ht0 : 0 < t) (hp : Pack G P) (hc : P.card = t) (hn : b ∉ P) (hm : 1 < (sols G t).card) : score (Fintype.card V) t (relaxed G t b).card ≤ L := by sorry
def relaxedValues : Set ℝ := {z |
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (P : Finset V) (b : V) (t : ℕ),
    G.IsAcyclic ∧ 0 < t ∧ MinSize G t ∧ Pack G P ∧ P.card = t ∧ b ∉ P ∧
    1 < (sols G t).card ∧ score (Fintype.card V) t (relaxed G t b).card = z}
theorem improves_to_relaxed (hs : HasStats n t m) (hz : 0 < score n t m) :
    ∃ z ∈ relaxedValues, score n t m < z := by sorry
theorem relaxed_lub : IsLUB relaxedValues L := by sorry
theorem order_ratio (hs : HasStats n t m) {c : ℝ} (hc : 0 < c) (h : c ≤ score n t m) :
    ((2 * (n:ℝ) - t) / t) ≤ 1 / c^2 := by sorry
theorem single_edge {V : Type} [Fintype V] {G : SimpleGraph V} (hg : G.IsAcyclic) (ht : MinSize G t) (ht0 : 0 < t) (hs : 0 < score (Fintype.card V) t (sols G t).card) : ∃ a b : V, ∃ H : SimpleGraph (V ⊕ V), H = Glue.joined G G a b ∧ H.IsAcyclic ∧ (G.Connected → H.Connected) ∧ MinSize H (2*t) ∧ (sols G t).card ^ 2 < (sols H (2*t)).card ∧ score (Fintype.card V) t (sols G t).card < score (Fintype.card (V ⊕ V)) (2*t) (sols H (2*t)).card := by sorry
theorem log_gap {V : Type} [Fintype V] {G : SimpleGraph V} {P : Finset V}
    (hg : G.IsAcyclic) (ht : MinSize G t) (ht0 : 0 < t)
    (hp : Pack G P) (hc : P.card = t) (hm : (sols G t).card = m)
    (hs : 0 < score (Fintype.card V) t m) :
    ∃ b ∉ P, let R : ℝ := (relaxed G t b).card
             Real.log (R / m) / t ≤ L - score (Fintype.card V) t m ∧
             Real.log (1 + 1 / (m:ℝ)) / t ≤ Real.log (R / m) / t ∧
             0 < Real.log (1 + 1 / (m:ℝ)) / t := by sorry
open Filter Topology
theorem near_extremizers (N T M : ℕ → ℕ) (h : ∀ i, HasStats (N i) (T i) (M i)) (hs : Tendsto (fun i => Real.exp (score (N i) (T i) (M i))) atTop (𝓝 (Real.exp L))) : Tendsto T atTop atTop ∧ ∃ C : ℝ, ∀ i, (N i : ℝ) / T i ≤ C := by sorry
theorem HasStats.two_le (hs : HasStats n t m) : 2 ≤ t := by sorry
theorem normalized_upper (hs : HasStats n t m) :
    (Real.exp (score n t m))^t ≤ (9/5:ℝ) ^ (((t:ℝ)-2)/4) := by sorry
theorem normalized_relaxed_supremum :
    IsLUB (Real.exp '' relaxedValues) (Real.exp L) := by sorry
theorem finite_window {k : ℕ} (hk : 0 < k) : ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (u : ℕ), G.IsTree ∧ Fintype.card V ≤ 1500*(3*k+8) ∧ 0 < u ∧ MinSize G u ∧ ∀ R : ℝ, R = score (Fintype.card V) u (sols G u).card → (∀ n t m, HasStats n t m → n ≤ 1500*(3*k+8) → score n t m ≤ R) ∧ 0 < Real.log (1 + 1 / ((sols G u).card:ℝ)) / u ∧ Real.log (1 + 1 / ((sols G u).card:ℝ)) / u ≤ L - R ∧ L - R ≤ 10/k := by sorry
end Forest
end
end

-- Sharp.Defs
section
noncomputable section
open Finset
open scoped Classical
namespace Forest.Sharp
variable {V : Type} [Fintype V]
def misses (G : SimpleGraph V) (t : ℕ) (y : V) : ℕ :=
  ((sols G t).filter fun D => y ∉ D).card
def popular (G : SimpleGraph V) (t : ℕ) (K : ℝ) : Finset V :=
  univ.filter fun y => K^2 * (misses G t y : ℝ) < (sols G t).card
def uncovered (G : SimpleGraph V) (P C : Finset V) : Finset V :=
  P.filter fun x => ∀ y ∈ C, ¬ G.Adj x y
end Forest.Sharp
end
end

-- Sharp.Weight
section
noncomputable section
open Finset
open scoped Classical
namespace Forest.Sharp
variable {V : Type} [Fintype V] {G : SimpleGraph V} {t : ℕ} {P : Finset V} {K : ℝ}
theorem choices (ht : MinSize G t) (hp : Pack G P) (hc : P.card = t) : ∃ f : Finset V → V → V, (∀ D x, G.Adj x (f D x)) ∧ (∀ D ∈ sols G t, P.image (f D) = D) ∧ (∀ D ∈ sols G t, ∀ x ∈ P, ∀ y ∈ D, G.Adj x y → f D x = y) := by sorry
theorem together (hk : 2 ≤ K) {y z : V} (hy : y ∈ popular G t K)
    (hz : z ∈ popular G t K) : ∃ D ∈ sols G t, y ∈ D ∧ z ∈ D := by sorry
theorem popular_card (ht : MinSize G t) (hp : Pack G P) (hc : P.card = t) (hk : 2 ≤ K) :
    (popular G t K).card + (uncovered G P (popular G t K)).card ≤ t := by sorry
theorem log_count {I A : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)] {S : Finset A} (hn : 0 < S.card) (f : A → ∀ i, J i) (hi : Set.InjOn f ↑S) (w : ∀ i, J i → ℝ) (hw : ∀ i y, 0 < w i y) : S.card * Real.log S.card ≤ ∑ i, ((S.card:ℝ) * Real.log (∑ y, w i y) - ∑ D ∈ S, Real.log (w i (f D i))) := by sorry
theorem favourite {A B : Type} [Fintype B] [DecidableEq B] {S : Finset A} {f : A → B} (hk : 2 ≤ K) (b : B) (hm : K^2 * (((S.filter fun D => f D ≠ b).card):ℝ) ≤ S.card) : ∃ w : B → ℝ, (∀ y, 0 < w y) ∧ S.card * Real.log (∑ y, w y) - (∑ D ∈ S, Real.log (w (f D))) ≤ S.card * ((Fintype.card B : ℝ)/K + 1/K) := by sorry
theorem weighted (ht : MinSize G t) (hp : Pack G P) (hc : P.card = t) (hk : 2 ≤ K) : Real.log ((sols G t).card : ℝ) ≤ (∑ x ∈ uncovered G P (popular G t K), Real.log ((block G x).card : ℝ)) + (Fintype.card V : ℝ)/K + (t : ℝ)/K := by sorry
end Forest.Sharp
end
end

-- Sharp.Branch
section
noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Forest.Sharp
variable {V : Type} {G : SimpleGraph V} {b : V}
theorem branch_injective (hg : G.IsAcyclic) {y z : V} (hy : G.Adj b y) (hz : G.Adj b z) (he : (G.deleteIncidenceSet b).connectedComponentMk y = (G.deleteIncidenceSet b).connectedComponentMk z) : y = z := by sorry
def branchLabel (hg : G.IsAcyclic) (b y : V) :
    (G.deleteIncidenceSet b).ConnectedComponent :=
  (G.deleteIncidenceSet b).connectedComponentMk
    (if hg.coloringTwo y = hg.coloringTwo b then b else y)
theorem branchLabel_inj (hg : G.IsAcyclic) {y z : V} (hy : G.Adj b y) (hz : G.Adj b z) (he : branchLabel hg b y = branchLabel hg b z) : y = z := by sorry
theorem branchLabel_const (hg : G.IsAcyclic) {x y z : V} (hx : x ≠ b) (hy : G.Adj x y) (hz : G.Adj x z) : branchLabel hg b y = branchLabel hg b z := by sorry
def mix (p : V → Prop) (D E : Finset V) : Finset V :=
  E.filter p ∪ D.filter fun z => ¬ p z
lemma mem_mix {p : V → Prop} {D E : Finset V} {z : V} :
    z ∈ mix p D E ↔ (z ∈ E ∧ p z) ∨ (z ∈ D ∧ ¬ p z) := by sorry
lemma mix_mix (p : V → Prop) (D E : Finset V) :
    mix p (mix p D E) (mix p E D) = D := by sorry
lemma mix_card (p : V → Prop) (D E : Finset V) :
    (mix p D E).card = (E.filter p).card + (D.filter fun z => ¬ p z).card := by sorry
variable [Fintype V] {t : ℕ} {P : Finset V} {K : ℝ}
lemma mix_lower {p : V → Prop} (hcst : ∀ x, x ≠ b → ∀ y z, G.Adj x y → G.Adj x z → (p y ↔ p z)) (hp : Pack G P) (hc : P.card = t) (hn : b ∉ P) {D E : Finset V} (hd : D ∈ relaxed G t b) (he : E ∈ relaxed G t b) : t ≤ (mix p D E).card ∧ ∀ x, x ≠ b → ∃ y ∈ mix p D E, G.Adj x y := by sorry
lemma mix_valid {p : V → Prop} (hcst : ∀ x, x ≠ b → ∀ y z, G.Adj x y → G.Adj x z → (p y ↔ p z)) (hp : Pack G P) (hc : P.card = t) (hn : b ∉ P) {D E : Finset V} (hd : D ∈ relaxed G t b) (he : E ∈ relaxed G t b) : mix p D E ∈ relaxed G t b := by sorry
def avoid (G : SimpleGraph V) (t : ℕ) (b : V) (S : Finset V) :=
  (relaxed G t b).filter fun D => ∀ z ∈ S, z ∉ D
lemma exchange (hg : G.IsAcyclic) (hp : Pack G P) (hc : P.card = t) (hn : b ∉ P) {S : Finset V} (hs : S ⊆ block G b) {y : V} (hy : G.Adj b y) (hys : y ∉ S) : (avoid G t b S).card * misses G t y ≤ (avoid G t b (insert y S)).card * (sols G t).card := by sorry
lemma avoid_bound (hg : G.IsAcyclic) (ht : MinSize G t) (hp : Pack G P) (hc : P.card = t) (hn : b ∉ P) (hk : 2 ≤ K) (hu : ∀ y ∈ popular G t K, ¬ G.Adj b y) (S : Finset V) (hs : S ⊆ block G b) : (1 / K^2) ^ S.card * ((relaxed G t b).card : ℝ) ≤ ((avoid G t b S).card : ℝ) := by sorry
lemma omission_fraction (hg : G.IsAcyclic) (ht : MinSize G t) (hp : Pack G P) (hc : P.card = t) (hn : b ∉ P) (hk : 2 ≤ K) (hu : ∀ y ∈ popular G t K, ¬ G.Adj b y) : ((sols G t).card : ℝ) + (1 / K^2) ^ (block G b).card * ((relaxed G t b).card : ℝ) ≤ ((relaxed G t b).card : ℝ) := by sorry
theorem fraction (hg : G.IsAcyclic) (ht : MinSize G t) (hp : Pack G P) (hc : P.card = t) (hn : b ∉ P) (hk : 2 ≤ K) (hu : ∀ y ∈ popular G t K, ¬ G.Adj b y) : (1 / (K^2)) ^ (block G b).card ≤ Real.log ((relaxed G t b).card : ℝ) - Real.log ((sols G t).card : ℝ) := by sorry
end Forest.Sharp
end
end

-- Sharp.Surplus
section
noncomputable section
open Finset
open scoped Classical
namespace Forest.Sharp
variable {V : Type} [Fintype V] {G : SimpleGraph V} {P C : Finset V} {t : ℕ}
omit [Fintype V] in
theorem adj_sum_swap (G : SimpleGraph V) (H Z : Finset V) :
    (∑ z ∈ Z, (H.filter (G.Adj z)).card) = ∑ y ∈ H, (Z.filter (G.Adj y)).card := by sorry
omit [Fintype V] in
theorem choose_neighbours {A B : Finset V} (hp : Pack G P) (ha : A ⊆ P)
    (h : ∀ x ∈ A, ∃ y ∈ B, G.Adj x y) : A.card ≤ B.card := by sorry
theorem compare_outer_sets (hg : G.IsAcyclic) (W H Z : Finset V) (dwh : Disjoint W H) (dwz : Disjoint W Z) (dhz : Disjoint H Z) (hw : ∀ x ∈ W, ∃ a ∈ W ∪ H, ∃ b ∈ W ∪ H, G.Adj x a ∧ G.Adj x b ∧ a ≠ b) (hh : ∀ y ∈ H, (∃ x ∈ W, G.Adj y x) ∧ ∃ z ∈ Z, G.Adj y z) (hz : ∀ z ∈ Z, ∃ q ∈ Z, G.Adj z q) (hwne : W.Nonempty) : H.card < Z.card := by sorry
theorem inside_bound (hg : G.IsAcyclic) (ht : MinSize G t) (hp : Pack G P) (hc : core G t ⊆ C) (hfp : uncovered G univ C ⊆ P) : (uncovered G univ C).card ≤ C.card := by sorry
theorem exception_count (hg : G.IsAcyclic) (ht : MinSize G t) (hp : Pack G P) (hc : core G t ⊆ C) : (uncovered G P C).card ≤ C.card + 2 * (uncovered G univ C \ P).card := by sorry
theorem small_exception {D : ℕ} (hg : G.IsAcyclic) (ht : MinSize G t) (hp : Pack G P) (hc : core G t ⊆ C) (hd : 4 * Fintype.card V + D*C.card < D*(uncovered G P C).card) : ∃ b : V, b ∉ P ∧ (block G b).card ≤ D ∧ ∀ y ∈ C, ¬ G.Adj b y := by sorry
end Forest.Sharp
end
end

-- Sharp.Threshold
section
noncomputable section
open Finset Real
open scoped Classical
namespace Forest.Sharp
theorem tangent_surplus {V : Type} {R : Finset V} {d : V → ℕ} {n t : ℕ} {B : ℝ} (ht : 0 < t) (htn : t ≤ n) (hb : B = (2*(n:ℝ)-t)/t) (hu : B ≤ 2916) (hd : ∀ x ∈ R, 0 < d x) (hbudget : (∑ x ∈ R, d x) + t ≤ n + R.card) (hr : 500 * (2*R.card) ≤ 501 * t) : (∑ x ∈ R, Real.log (d x)) ≤ t * Real.log B / 2 + 12*(t:ℝ)/1000 := by sorry
theorem many_uncovered {V : Type} [Fintype V] {G : SimpleGraph V} {P R : Finset V} {t m : ℕ} (ht : MinSize G t) (hp : Pack G P) (hc : P.card = t) (hr : R ⊆ P) (hs : HasStats (Fintype.card V) t m) (h : 1/54 ≤ score (Fintype.card V) t m) (hw : Real.log (m:ℝ) ≤ (∑ x ∈ R, Real.log ((block G x).card : ℝ)) + (Fintype.card V:ℝ)/1000000 + (t:ℝ)/1000000) : 501 * t < 500 * (2 * R.card) := by sorry
end Forest.Sharp
end
end

-- Sharp
section
noncomputable section
open Finset Real
open scoped Classical
namespace Forest.Sharp
def saving (d : ℕ) : ℝ := (1 / (1000000:ℝ)^2) ^ (d : ℝ)
theorem saving_eq (d : ℕ) : saving d = (1 / (1000000:ℝ)^2) ^ d := by sorry
theorem saving_pos (d : ℕ) : 0 < saving d := by sorry
theorem saving_anti {d e : ℕ} (h : d ≤ e) : saving e ≤ saving d := by sorry
def gapConstant := saving 3000000
theorem gap_pos : 0 < gapConstant := by sorry
theorem uniform_gain {V : Type} [Fintype V] {G : SimpleGraph V} {t : ℕ} {P : Finset V} (hg : G.IsAcyclic) (ht : MinSize G t) (ht0 : 0 < t) (hp : Pack G P) (hc : P.card = t) (h : 1/54 ≤ score (Fintype.card V) t (sols G t).card) : ∃ b ∉ P, (block G b).card ≤ 3000000 ∧ gapConstant ≤ Real.log ((relaxed G t b).card:ℝ) - Real.log ((sols G t).card:ℝ) := by sorry
theorem pointwise {n t m : ℕ} (hs : HasStats n t m) (high : 1/54 ≤ score n t m) :
    gapConstant / (t:ℝ) ≤ L - score n t m := by sorry
theorem rate_of_max {N n t m : ℕ} (hN : 33000 ≤ N) (hs : HasStats n t m) (hn : n ≤ N) (hmax : ∀ i j a, HasStats i j a → i ≤ N → score i j a ≤ score n t m) : gapConstant / (N:ℝ) ≤ L - score n t m ∧ L - score n t m ≤ 90000 / (N:ℝ) := by sorry
theorem sharp_rate {N : ℕ} (hN : 33000 ≤ N) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (u : ℕ),
      G.IsTree ∧ Fintype.card V ≤ N ∧ 0 < u ∧ MinSize G u ∧
      let z := score (Fintype.card V) u (sols G u).card
      (∀ i j a, HasStats i j a → i ≤ N → score i j a ≤ z) ∧
      0 < gapConstant ∧ gapConstant / (N:ℝ) ≤ L - z ∧ L - z ≤ 90000 / (N:ℝ) := by sorry
end Forest.Sharp
end
end

-- Exact
section
noncomputable section
open Finset Real
open scoped Classical
namespace Forest.Sharp
theorem tangent_display {V : Type} {R : Finset V} {d : V → ℕ} {n t : ℕ} {B : ℝ} (ht : 0 < t) (htn : t ≤ n) (hb : B = (2*(n:ℝ)-t)/t) (hu : B ≤ 2916) (hd : ∀ x ∈ R, 0 < d x) (hbudget : (∑ x ∈ R, d x) + t ≤ n + R.card) : 0 ≤ Real.log B - 1 + 1/B ∧ Real.log B - 1 + 1/B ≤ 12 ∧ (∑ x ∈ R, Real.log (d x)) ≤ t * Real.log B / 2 + ((R.card:ℝ) - t/2) * (Real.log B - 1 + 1/B) := by sorry
theorem many_exceptions {V : Type} [Fintype V] {G : SimpleGraph V} {t : ℕ} {P : Finset V}
    (hg : G.IsAcyclic) (ht : MinSize G t) (ht0 : 0 < t) (hp : Pack G P) (hc : P.card = t)
    (h : 1/54 ≤ score (Fintype.card V) t (sols G t).card) :
    let C := popular G t 1000000
    t + 500*C.card < 500*(uncovered G P C).card ∧
    t < 1000*(uncovered G univ C \ P).card ∧
    ∃ b ∉ P, (block G b).card ≤ 3000000 ∧ ∀ y ∈ C, ¬ G.Adj b y := by sorry
theorem fraction_of_relaxed {V : Type} [Fintype V] {G : SimpleGraph V} {t : ℕ} {P : Finset V} (hg : G.IsAcyclic) (ht : MinSize G t) (ht0 : 0 < t) (hp : Pack G P) (hc : P.card = t) (h : 1/54 ≤ score (Fintype.card V) t (sols G t).card) : ∃ b ∉ P, (block G b).card ≤ 3000000 ∧ ((sols G t).card : ℝ) + gapConstant * (relaxed G t b).card ≤ (relaxed G t b).card := by sorry
theorem exact_pointwise {n t m : ℕ} (hs : HasStats n t m) (high : 1/54 ≤ score n t m) :
    gapConstant / (t:ℝ) ≤ log (exp L / exp (score n t m)) := by sorry
theorem rounding {N : ℕ} (hn : 33000 ≤ N) :
    let k := (N-12000)/4500
    4 ≤ k ∧ 1500*(3*k+8) ≤ N ∧ N < 4500*k+16500 ∧ 4500*k+16500 ≤ 9000*k := by sorry
theorem any_best_sharp {N : ℕ} (hN : 33000 ≤ N) {V : Type} [Fintype V]
    {G : SimpleGraph V} {t : ℕ} (hg : G.IsTree) (hn : Fintype.card V ≤ N)
    (ht : 0 < t) (hmin : MinSize G t)
    (hmax : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) (u : ℕ), H.IsTree →
      Fintype.card W ≤ N → 0 < u → MinSize H u →
      exp (score (Fintype.card W) u (sols H u).card) ≤
        exp (score (Fintype.card V) t (sols G t).card)) :
    let S_N := exp (score (Fintype.card V) t (sols G t).card)
    0 < gapConstant ∧ gapConstant / (N:ℝ) ≤ log (exp L / S_N) ∧
      log (exp L / S_N) ≤ 90000 / (N:ℝ) := by sorry
end Forest.Sharp
end
end

-- WeightDisplays
section
noncomputable section
open Finset
open scoped Classical
namespace Forest.Sharp
variable {I A : Type} {J : I → Type} {P R : Finset I} {S : Finset A} {K : ℝ}
def symbolWeight (R : Finset I) (b : ∀ i, J i) (K : ℝ) (i : I) (y : J i) : ℝ :=
  if i ∈ R ∨ y = b i then 1 else 1 / K
def wordWeight (P R : Finset I) (b : ∀ i, J i) (K : ℝ) (u : ∀ i, J i) : ℝ :=
  ∏ i ∈ P, symbolWeight R b K i (u i)
theorem symbolWeight_pos (hk : 0 < K) (R : Finset I) (b : ∀ i, J i) (i : I) (y : J i) :
    0 < symbolWeight R b K i y := by sorry
theorem wordWeight_partition [∀ i, Fintype (J i)] (hr : R ⊆ P) (b : ∀ i, J i) (K : ℝ) : (∑ u : (∀ i : ↥P, J i.val), ∏ i : ↥P, symbolWeight R b K i.val (u i)) = (∏ i ∈ R, (Fintype.card (J i) : ℝ)) * ∏ i ∈ P \ R, (1 + ((Fintype.card (J i) : ℝ) - 1) / K) := by sorry
theorem wordWeight_sum [∀ i, Fintype (J i)] {n : ℕ} (hk : 0 < K)
    (hr : R ⊆ P) (b : ∀ i, J i) (f : A → ∀ i, J i)
    (hi : Set.InjOn (fun D (i : ↥P) => f D i.val) ↑S)
    (hn : ∑ i ∈ P, Fintype.card (J i) ≤ n) :
    let U := ∏ i ∈ R, (Fintype.card (J i) : ℝ)
    let Z := U * ∏ i ∈ P \ R, (1 + ((Fintype.card (J i) : ℝ) - 1) / K)
    (∑ D ∈ S, wordWeight P R b K (f D)) ≤ Z ∧ Z ≤ Real.exp (n / K) * U := by sorry
theorem mean_log_le_log_mean {w : A → ℝ} (hs : 0 < S.card) (hw : ∀ D ∈ S, 0 < w D) :
    (∑ D ∈ S, Real.log (w D)) / S.card ≤ Real.log ((∑ D ∈ S, w D) / S.card) := by sorry
theorem wordWeight_log [∀ i, DecidableEq (J i)] (hk : 1 ≤ K) (hs : 0 < S.card)
    (b : ∀ i, J i) (f : A → ∀ i, J i)
    (hm : ∀ i ∈ P \ R, K^2 * (((S.filter fun D => f D i ≠ b i).card) : ℝ) ≤ S.card) :
    let w := fun D => wordWeight P R b K (f D)
    Real.log ((∑ D ∈ S, w D) / S.card) ≥ (∑ D ∈ S, Real.log (w D)) / S.card ∧
    (∑ D ∈ S, Real.log (w D)) / S.card ≥ -((P.card : ℝ) * Real.log K) / K^2 ∧
    -((P.card : ℝ) * Real.log K) / K^2 ≥ -(P.card : ℝ) / K := by sorry
variable {V : Type} [Fintype V] {G : SimpleGraph V} {t : ℕ} {Q : Finset V}
theorem representative_encoding (ht : MinSize G t) (hp : Pack G Q) (hc : Q.card = t) : ∃ f : Finset V → ∀ x, ↥(block G x), Set.InjOn (fun D (x : ↥Q) => f D x.val) ↑(sols G t) ∧ ∀ D ∈ sols G t, ∀ x ∈ Q, ∀ y : ↥(block G x), (f D x = y ↔ y.val ∈ D) := by sorry
theorem favourite_unique {B : Type} [DecidableEq B] (hk : 2 ≤ K) (hs : 0 < S.card) (g : A → B) {b c : B} (hb : K^2 * (((S.filter fun D => g D ≠ b).card) : ℝ) ≤ S.card) (hc : K^2 * (((S.filter fun D => g D ≠ c).card) : ℝ) ≤ S.card) : b = c := by sorry
def packingWeight (G : SimpleGraph V) (Q : Finset V) (t : ℕ) (K : ℝ) (D : Finset V) : ℝ :=
  ∏ x ∈ Q, if ∀ y ∈ popular G t K, G.Adj x y → y ∈ D then 1 else 1/K
theorem packingWeight_encoding (ht : MinSize G t) (hp : Pack G Q) (hc : Q.card = t)
    (hk : 2 ≤ K) :
    let R' := uncovered G Q (popular G t K)
    ∃ (b : ∀ x, ↥(block G x)) (f : Finset V → ∀ x, ↥(block G x)),
      Set.InjOn (fun D (x : ↥Q) => f D x.val) ↑(sols G t) ∧
      (∀ x ∈ Q \ R', K^2 * ((((sols G t).filter fun D => f D x ≠ b x).card) : ℝ)
        ≤ (sols G t).card) ∧
      ∀ D ∈ sols G t, packingWeight G Q t K D = wordWeight Q R' b K (f D) := by sorry
theorem packingWeight_sum (ht : MinSize G t) (hp : Pack G Q) (hc : Q.card = t)
    (hk : 2 ≤ K) :
    let R' := uncovered G Q (popular G t K)
    let U := ∏ x ∈ R', ((block G x).card : ℝ)
    let Z := U * ∏ x ∈ Q \ R', (1 + (((block G x).card : ℝ) - 1) / K)
    (∑ D ∈ sols G t, packingWeight G Q t K D) ≤ Z ∧
      Z ≤ Real.exp ((Fintype.card V : ℝ) / K) * U := by sorry
theorem packingWeight_log (ht : MinSize G t) (hp : Pack G Q) (hc : Q.card = t)
    (hk : 2 ≤ K) :
    let M := ((sols G t).card : ℝ)
    let w := packingWeight G Q t K
    Real.log ((∑ D ∈ sols G t, w D) / M) ≥ (∑ D ∈ sols G t, Real.log (w D)) / M ∧
    (∑ D ∈ sols G t, Real.log (w D)) / M ≥ -((t : ℝ) * Real.log K) / K^2 ∧
    -((t : ℝ) * Real.log K) / K^2 ≥ -(t : ℝ) / K := by sorry
end Forest.Sharp
end
end

-- EveryOrder
section
noncomputable section
open Finset Real
open scoped Classical
namespace Forest.Sharp
theorem two_vertex_stats : ∃ m, HasStats 2 2 m := by sorry
theorem best_all {N : ℕ} (hN : 2 ≤ N) : ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (u : ℕ), G.IsTree ∧ Fintype.card V ≤ N ∧ 0 < u ∧ MinSize G u ∧ ∀ n t m, HasStats n t m → n ≤ N → score n t m ≤ score (Fintype.card V) u (sols G u).card := by sorry
def treeValues (N : ℕ) : Set ℝ := {z | ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (t : ℕ),
  G.IsTree ∧ Fintype.card V ≤ N ∧ 0 < t ∧ MinSize G t ∧
  z = exp (score (Fintype.card V) t (sols G t).card)}
theorem finite_max_exists {N : ℕ} (hN : 2 ≤ N) : ∃ x, IsGreatest (treeValues N) x := by sorry
theorem finite_max_mono {N M : ℕ} (h : N ≤ M) {x y : ℝ}
    (hx : IsGreatest (treeValues N) x) (hy : IsGreatest (treeValues M) y) : x ≤ y := by sorry
theorem sharp_log_ratio {N : ℕ} (hN : 33000 ≤ N) {S_N : ℝ} (h : IsGreatest (treeValues N) S_N) : 0 < gapConstant ∧ gapConstant / (N:ℝ) ≤ log (exp L / S_N) ∧ log (exp L / S_N) ≤ 90000 / (N:ℝ) := by sorry
theorem avoid_partition {V : Type} [Fintype V] (G : SimpleGraph V) (t : ℕ) (b : V) : avoid G t b ∅ = relaxed G t b ∧ avoid G t b (block G b) = relaxed G t b \ sols G t := by sorry
theorem avoid_exact {V : Type} [Fintype V] (G : SimpleGraph V) (t : ℕ) (b : V) : (avoid G t b ∅).card = (relaxed G t b).card ∧ (avoid G t b (block G b)).card = (relaxed G t b).card - (sols G t).card := by sorry
end Forest.Sharp
end
end

-- Solution
section
noncomputable section
namespace Forest
open Finset Real
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {P D : Finset V} {t : ℕ}
theorem tight_blocks (hp : Pack G P) (hc : P.card = t) (hd : D ∈ sols G t) : (∀ p ∈ P, ∃! y, y ∈ D ∧ G.Adj p y) ∧ (∀ y ∈ D, ∃ p ∈ P, G.Adj p y) := by sorry
omit [Fintype V] in
theorem relaxed_minimum (hp : Pack G P) (hc : P.card = t) {b : V} (hb : b ∉ P)
    (hd : ∀ x, x ≠ b → ∃ y ∈ D, G.Adj x y) : t ≤ D.card := by sorry
theorem any_best_tree {k : ℕ} (hk : 0 < k) (hg : G.IsTree) (hn : Fintype.card V ≤ 1500*(3*k+8)) (ht : 0 < t) (hmin : MinSize G t) (hmax : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) (u : ℕ), H.IsTree → Fintype.card W ≤ 1500*(3*k+8) → 0 < u → MinSize H u → exp (score (Fintype.card W) u (sols H u).card) ≤ exp (score (Fintype.card V) t (sols G t).card)) : 0 < log (1 + 1 / ((sols G t).card:ℝ)) / t ∧ log (1 + 1 / ((sols G t).card:ℝ)) / t ≤ log (exp L / exp (score (Fintype.card V) t (sols G t).card)) ∧ log (exp L / exp (score (Fintype.card V) t (sols G t).card)) ≤ 10/k := by sorry
theorem epsilon_tree {ε : ℝ} (he : 0 < ε) : ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (u : ℕ), H.IsTree ∧ 0 < u ∧ MinSize H u ∧ (Fintype.card W:ℝ) ≤ 45000/ε + 16500 ∧ 0 < log (exp L / exp (score (Fintype.card W) u (sols H u).card)) ∧ log (exp L / exp (score (Fintype.card W) u (sols H u).card)) < ε := by sorry
theorem exact_degree_budget [DecidableRel G.Adj] (hg : G.IsAcyclic) (ht : MinSize G t)
    (hp : Pack G P) (hc' : P.card = t) :
    let R := P ∩ free G t
    let A := R ∩ core G t
    let Q := R \ A
    2*A.card + Q.card + (t - R.card - A.card) = t ∧
      (∑ x ∈ Q, (G.degree x - 1)) ≤ t - 2 := by sorry
theorem loss_product {V : Type} {A R : Finset V} {d : V → ℕ} {n t m : ℕ} (ht : 0 < t) (htn : t ≤ n) (hd : ∀ x ∈ R, 0 < d x) (ha : A ⊆ R) (hsize : A.card + R.card ≤ t) (hsum : (∑ x ∈ R, d x) + (t - R.card) ≤ n) (hm : Real.log m ≤ ∑ x ∈ R, Real.log (d x)) : (exp (score n t m))^(2*t) ≤ ∏ x ∈ R \ A, (d x : ℝ)^2 / (2 * (d x : ℝ) - 1) := by sorry
theorem pointwise_loss {d : ℕ} (hd : 0 < d) :
    ((d:ℝ)^2 / (2*(d:ℝ)-1))^2 ≤ (9/5:ℝ)^(d-1) := by sorry
theorem positive_minimum_iff :
    (∃ u, 0 < u ∧ MinSize G u) ↔ Nonempty V ∧ ∀ x, ∃ y, G.Adj x y := by sorry
theorem component_average {n₁ n₂ t₁ t₂ : ℝ} (h : 0 < t₁) (h' : 0 < t₂) : (2*(n₁+n₂)-(t₁+t₂))/(t₁+t₂) = (t₁*((2*n₁-t₁)/t₁) + t₂*((2*n₂-t₂)/t₂))/(t₁+t₂) := by sorry
theorem few_free_power (ht : MinSize G t) (ht0 : 0 < t) (hp : Pack G P) (hc : P.card = t) (h : 2 * (P ∩ free G t).card ≤ t) : ((sols G t).card : ℝ)^2 ≤ ((2 * (Fintype.card V : ℝ) - t) / t)^t := by sorry
theorem degree_step_ratio {u : ℝ} (h : 3 ≤ u) : 4*u^2*(2*u+1) - 3*(u+1)^2*(2*u-1) = (2*u-5)*u^2+3 ∧ ((u+1)^2/(2*(u+1)-1)) / (u^2/(2*u-1)) ≤ 4/3 := by sorry
omit [Fintype V] in
theorem positive_summand {A R : Finset V} {d : V → ℕ} {n m : ℕ}
    (ht : 0 < t) (htn : t ≤ n) (hd : ∀ x ∈ R, 0 < d x) (ha : A ⊆ R)
    (hsize : A.card + R.card ≤ t) (hbudget : ∑ x ∈ R \ A, (d x - 1) ≤ t - 2)
    (hsum : (∑ x ∈ R, d x) + (t - R.card) ≤ n)
    (hm : log m ≤ ∑ x ∈ R, log (d x)) (hpos : 0 < score n t m) :
    let B := (2 * (n:ℝ) - t) / t
    ∃ x ∈ R \ A, 0 < 2*(d x:ℝ)/sqrt B - 1 - 1/B ∧
      sqrt B < 2*(d x:ℝ) ∧ 2*(d x:ℝ) ≤ 2*(t:ℝ) := by sorry
namespace FourLeg
theorem figure_blocks : tree.neighborFinset 1 = {0,2} ∧ tree.neighborFinset 2 = {1,3} ∧ tree.neighborFinset 5 = {4,6} ∧ tree.neighborFinset 6 = {5} ∧ tree.neighborFinset 8 = {7,9} ∧ tree.neighborFinset 9 = {8} ∧ tree.neighborFinset 11 = {10,12} ∧ tree.neighborFinset 12 = {11} := by sorry
theorem central_set : ({1,2,4,5,7,8,10,11} : Finset Vertex) ∈ rooted tree 8 4 ∧ (4 : Vertex) ∉ packing ∧ (3 : Vertex) ∉ packing := by sorry
end FourLeg
namespace Sep
theorem seed_strict : log 30 < 5 ∧ (1:ℝ)/54 < 1 - 100000/101987 - 5/8008 ∧ 1 - 100000/101987 - 5/8008 < score 13 8 30 - log 30 / 8008 ∧ ∃ m, HasStats 13013 8008 m ∧ score 13 8 30 - log 30 / 8008 ≤ score 13013 8008 m := by sorry
set_option maxRecDepth 4000 in
theorem cost_constants : (4:ℝ)^2*(9/5)*2916^2 < (53/20)^20 ∧ (53:ℝ)/20 < (21/20)^20 ∧ log (4*2916*sqrt (9/5)) < 200*log (21/20) ∧ 200*log (21/20) ≤ 10 := by sorry
theorem strict_cost {r z : ℝ} (hl : 1 ≤ r) (hu : r ≤ 2916) (hz : z ≤ Real.log (9/5)/4) : log 4 + 2*z + log r - 1 + 3/r < 10 ∧ (3 ≤ r → log 4 + 2*z + log r - 1 + 3/r ≤ log (4*2916*sqrt (9/5))) := by sorry
end Sep
namespace DoubleHub
theorem connected : tree.Connected := by sorry
end DoubleHub
end Forest
end
end
