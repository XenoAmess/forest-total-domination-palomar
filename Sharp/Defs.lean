module

public import Forest

@[expose] public section

/-! Frequency threshold for a uniform lower bound on the truncation error. -/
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
