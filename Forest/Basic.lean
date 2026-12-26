module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr

@[expose] public section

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

@[simp] theorem mem_sols {G : SimpleGraph V} {t : ℕ} {D : Finset V} :
    D ∈ sols G t ↔ Dom G D ∧ D.card = t := by simp [sols]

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
