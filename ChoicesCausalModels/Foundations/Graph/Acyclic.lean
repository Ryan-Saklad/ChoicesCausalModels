module

public import Mathlib.Data.Finset.Basic

@[expose] public section

/-! # Acyclic finite parent graphs

A directed graph on `ι` given by finite parent sets `parents : ι → Finset ι` is acyclic when the
vertices admit a natural-number ranking strictly increasing along every parent-to-child edge.
-/

namespace ChoicesCausalModels.Foundations.Graph

universe u

/-- The graph has no cycle: the variables can be ranked so that every parent comes before its
child. -/
def Acyclic {ι : Type u} (parents : ι → Finset ι) : Prop :=
  ∃ rank : ι → ℕ, ∀ i, ∀ j ∈ parents i, rank j < rank i

end ChoicesCausalModels.Foundations.Graph
