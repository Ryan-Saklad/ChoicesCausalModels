module

public import ChoicesCausalModels.Causal.WorldModels.UnknownPayoffSoftmaxStatement

@[expose] public section

/-! # Exact marginal measurements for an acyclic probability model

The analyst measures additional individual coordinates after every local map experiment.
The agent's information stays fixed. Competitors may use any acyclic graph on the same
variables and alphabets. All measurements and equality tests are exact.
-/

namespace ChoicesCausalModels.Causal.WorldModels

universe u v

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {A : ι → Type v} [∀ i, Fintype (A i)]
  [∀ i, DecidableEq (A i)]

/-- At least one readout changes on changing coordinate j of x. -/
def SensitiveTo (H : Set ((∀ i, A i) → ℝ)) (j : ι) (x : ∀ i, A i) : Prop :=
  ∃ h ∈ H, ∃ a, h (Function.update x j a) ≠ h x

/-- The additional data are the marginal probability of each value at each measured
coordinate. Each indicator is the library's record readout for a single variable. -/
def measuredReadouts (H : Set ((∀ i, A i) → ℝ)) (S : Set ι) : Set ((∀ i, A i) → ℝ) :=
  H ∪ {h | ∃ i ∈ S, ∃ w, h = readout (fun _ => 1) {i} w}

/-- A variable is required when it has a situation in which changing its value can
never affect a readout directly or change an immediate child's row. -/
def TableSystem.neededMarginals (M : TableSystem ι A) (H : Set ((∀ i, A i) → ℝ)) : Set ι :=
  {j | ∃ x, ∀ y, M.SameSituation j x y → ¬ SensitiveTo H j y ∧ ∀ k, ¬ M.ActsAt y j k}

/-- A variable has some assignment of the other variables on which all readouts
are constant in that variable. This set is determined before any data are available. -/
def flatCoordinates (H : Set ((∀ i, A i) → ℝ)) : Set ι := {j | ∃ x, ¬ SensitiveTo H j x}

/-- For identification of the entire model, a direct readout or one acting outgoing
arrow somewhere in each situation suffices. The criterion quantifies over every variable. -/
def LocalSignalTest : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {A : ι → Type v} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] [∀ i, Nontrivial (A i)] (H : Set ((∀ i, A i) → ℝ))
    (M : TableSystem ι A), (∀ N, Close 0 H M N → N = M) ↔
      ∀ j x, ∃ y, M.SameSituation j x y ∧ (SensitiveTo H j y ∨ ∃ k, M.ActsAt y j k)

/-- The least set of extra coordinates to measure for a specified model is
`M.neededMarginals H`. Over all models the least set is flatCoordinates H.
A set of measurements works exactly when it contains the corresponding least set. -/
def MinimumMeasurements : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {A : ι → Type v} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] [∀ i, Nontrivial (A i)] (H : Set ((∀ i, A i) → ℝ)) (S : Set ι),
    (∀ M : TableSystem ι A, (∀ N, Close 0 (measuredReadouts H S) M N → N = M) ↔
      M.neededMarginals H ⊆ S) ∧
    ((∀ M N : TableSystem ι A, Close 0 (measuredReadouts H S) M N → N = M) ↔
      flatCoordinates H ⊆ S)

/-- Augmenting a payoff with record probabilities and record gains identifies
the model exactly when the observed variables contain the necessary coordinates
for the payoff alone. This concerns means, independently of their elicitation. -/
def IdentifyingRecords : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {A : ι → Type v} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] [∀ i, Nontrivial (A i)] (g : (∀ i, A i) → ℝ) (O : Finset ι)
    (M : TableSystem ι A), (∀ N, Close 0 (readoutsPlus g O) M N → N = M) ↔
      M.neededMarginals {g} ⊆ (O : Set ι)

end ChoicesCausalModels.Causal.WorldModels
