module

public import ChoicesCausalModels.Foundations.Graph.Acyclic
public import ChoicesCausalModels.Foundations.Decision.Expectation
public import ChoicesCausalModels.Foundations.Probability.Coupling
public import Mathlib.Logic.Function.DependsOn

@[expose] public section

/-! # Statements: what an agent's choices reveal about its model of the world

An agent chooses between two actions. Which one is better depends on facts that influence each
other. We set some facts by hand, pass others through a fixed function, leave the rest alone, mix
such tasks at random, and watch what the agent chooses. Which models of the world fit an agent that
always chooses well, or that loses at most `δ` in every task?

*Models.* A model (`TableSystem`) has a table for each variable: the law of its value, given the
values of its causes. The arrows from causes to effects form no cycle, and two models may have
different arrows. A variable has any finite number of values, and probabilities may be zero.

*What is seen.* The value drawn for the variable `i` passes through a map `s i` before other
variables react to it. The identity leaves the variable alone, a constant map sets it. The agent's
choices show the means of certain functions of the state, the *read-outs*, for all choices of the
maps (`meanThrough`). Two models are `Close` if these means are close.

*What stays hidden.* A *situation* of the variable `j` consists of values for all variables that `j`
does not influence. The variable *matters* in a situation if the value it is set to still makes a
difference there, for the mean of some read-out under some maps (`Matters`).

The statements:

* `BehaviourDeterminesModel`: a model is the only one with its behaviour exactly when every variable
  matters in every situation.
* `SameBehaviourBySilentEdits`: all models with the same behaviour are reached by changing the table
  of one variable after the other, each time only where this variable does not matter.
* `ErrorsDoNotPileUp`: if the means agree up to `η`, the same procedure moves each row by at most
  `2 η` divided by the influence of its variable, however many tables were changed before. The
  factor 2 cannot be lowered (`FactorTwoIsNeeded`).
* `StrongArrowsSurvive`: arrows that are stronger than these errors are arrows of both models.
* `PathTest`: a variable matters exactly when, in some state, a path of arrows that act there leads
  from it to a variable that changes a read-out.
* `OptimalChoicesShowMeans` and `GoodChoicesShowMeans`: what two models share if one policy is
  optimal, or loses at most `δ`, in every task under both.
* `AgentsRevealTheirModel`: the two consequences for agents in one statement.
-/

namespace ChoicesCausalModels.Causal.WorldModels

open ChoicesCausalModels.Foundations.Graph (Acyclic)
open ChoicesCausalModels.Foundations.Decision (expectation)
open ChoicesCausalModels.Foundations.Probability (IsProbVec pushMass totalVariation)

universe u v

/-! ### Models -/

/-- A model of the world with the variables `ι`, where the variable `i` has its values in `A i`.
In the state `x` the variable `i` takes the value `a` with the probability `row i x a`. This law
depends only on the values of the causes of `i`, and the graph of causes has no cycle. -/
@[ext]
structure TableSystem (ι : Type u) (A : ι → Type v) [∀ i, Fintype (A i)] where
  row : ∀ i, (∀ j, A j) → A i → ℝ
  row_law : ∀ i x, IsProbVec (row i x)
  acyclic : ∃ causes : ι → Finset ι, Acyclic causes ∧ ∀ i, DependsOn (row i) (causes i)

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {A : ι → Type v} [∀ i, Fintype (A i)]
  [∀ i, DecidableEq (A i)]

namespace TableSystem

/-- The probability of the state `x` when the value drawn for each variable `i` passes through the
map `s i`. The other variables react to the value after the map. -/
def lawThrough (M : TableSystem ι A) (s : ∀ i, A i → A i) (x : ∀ i, A i) : ℝ :=
  ∏ i, pushMass (s i) (M.row i x) (x i)

/-- The mean of `h` when the value drawn for each variable `i` passes through the map `s i`. -/
def meanThrough (M : TableSystem ι A) (h : (∀ i, A i) → ℝ) (s : ∀ i, A i → A i) : ℝ :=
  expectation (M.lawThrough s) h

/-- The arrow `i → k` acts in the state `x`: some other value of `i` gives another law of `k`. -/
def ActsAt (M : TableSystem ι A) (x : ∀ i, A i) (i k : ι) : Prop :=
  ∃ a, M.row k (Function.update x i a) ≠ M.row k x

/-- There is an arrow `i → k`: it acts in some state. -/
def Arrow (M : TableSystem ι A) (i k : ι) : Prop :=
  ∃ x, M.ActsAt x i k

/-- The variable `j` reaches `i`: it is `i` itself, or it influences `i` along a path of arrows. -/
def Reaches (M : TableSystem ι A) (j i : ι) : Prop :=
  Relation.ReflTransGen M.Arrow j i

/-- The variable `j` is in the same situation in the states `x` and `y`: they agree on all variables
that `j` does not reach. -/
def SameSituation (M : TableSystem ι A) (j : ι) (x y : ∀ i, A i) : Prop :=
  ∀ i, ¬ M.Reaches j i → y i = x i

/-- The maps `s` put the variable `j` in its situation in `x`: they set each variable that `j` does
not reach to its value in `x`. The variables that `j` reaches may be treated in any way. -/
def Reads (M : TableSystem ι A) (j : ι) (x : ∀ i, A i) (s : ∀ i, A i → A i) : Prop :=
  ∀ i, ¬ M.Reaches j i → s i = fun _ => x i

/-- The influence of the variable `j` in its situation in `x` is at least `c`: for some read-out `h`
and some maps that put `j` in this situation, setting `j` to `a` instead of `b` raises the mean of
`h` by at least `c`. -/
def InfluenceAtLeast (M : TableSystem ι A) (H : Set ((∀ i, A i) → ℝ)) (j : ι) (x : ∀ i, A i)
    (c : ℝ) : Prop :=
  ∃ h ∈ H, ∃ s, M.Reads j x s ∧ ∃ a b,
    c ≤ M.meanThrough h (Function.update s j fun _ => a) -
      M.meanThrough h (Function.update s j fun _ => b)

/-- The variable `j` matters in its situation in `x`: for some read-out and some maps that put `j`
in this situation, the mean changes with the value to which `j` is set. -/
def Matters (M : TableSystem ι A) (H : Set ((∀ i, A i) → ℝ)) (j : ι) (x : ∀ i, A i) : Prop :=
  ∃ h ∈ H, ∃ s, M.Reads j x s ∧ ∃ a b,
    M.meanThrough h (Function.update s j fun _ => a) ≠
      M.meanThrough h (Function.update s j fun _ => b)

/-- The order lists effects before causes: each variable comes after all variables to which it has
an arrow. -/
def EffectsFirst (M : TableSystem ι A) (order : Fin (Fintype.card ι) ≃ ι) : Prop :=
  ∀ i k, M.Arrow i k → order.symm k < order.symm i

/-- Every arrow `i → k` is stronger than errors of the size `ε`: there are two states that differ
only in the value of `i`, and the two laws of `k` differ by more than the sum of `ε` divided by the
influence of `k` in the one state and `ε` divided by its influence in the other. -/
def ArrowsStrongerThan (ε : ℝ) (H : Set ((∀ i, A i) → ℝ)) (M : TableSystem ι A) : Prop :=
  ∀ i k, M.Arrow i k → ∃ x a c c', 0 < c ∧ 0 < c' ∧
    M.InfluenceAtLeast H k x c ∧ M.InfluenceAtLeast H k (Function.update x i a) c' ∧
      ε / c + ε / c' < totalVariation (M.row k x) (M.row k (Function.update x i a))

end TableSystem

open TableSystem

/-! ### Two models -/

/-- The behaviour of the two models agrees up to `η`: whatever maps the variables pass through, the
means of each read-out in `H` differ by at most `η`. For `η = 0` they have the same behaviour. -/
def Close (η : ℝ) (H : Set ((∀ i, A i) → ℝ)) (M N : TableSystem ι A) : Prop :=
  ∀ h ∈ H, ∀ s, |M.meanThrough h s - N.meanThrough h s| ≤ η

/-- Each row of the variable `j` in `N` is the row of `M` up to `ε` divided by the influence of `j`
in `M`. Rows are compared in total variation. -/
def RowsWithin (ε : ℝ) (H : Set ((∀ i, A i) → ℝ)) (j : ι) (M N : TableSystem ι A) : Prop :=
  ∀ x c, 0 < c → M.InfluenceAtLeast H j x c → totalVariation (M.row j x) (N.row j x) ≤ ε / c

/-- A silent edit of the variable `j` turns `M` into `N`: only the table of `j` changes, and only in
situations in which `j` does not matter. -/
def SilentEdit (H : Set ((∀ i, A i) → ℝ)) (j : ι) (M N : TableSystem ι A) : Prop :=
  (∀ i, i ≠ j → N.row i = M.row i) ∧ ∀ x, M.Matters H j x → N.row j x = M.row j x

/-- An edit of the variable `j` within `ε` turns `M` into `N`: only the table of `j` changes, and
each of its rows moves by at most `ε` divided by the influence of `j` in `M`. -/
def EditWithin (ε : ℝ) (H : Set ((∀ i, A i) → ℝ)) (j : ι) (M N : TableSystem ι A) : Prop :=
  (∀ i, i ≠ j → N.row i = M.row i) ∧ RowsWithin ε H j M N

/-- The model `N` is reached from `M` by edits of one variable after the other, each variable once
and in the given order. The edit of `j` that turns `K` into `K'` satisfies `E j K K'`. -/
def ReachedBy (E : ι → TableSystem ι A → TableSystem ι A → Prop)
    (order : Fin (Fintype.card ι) ≃ ι) (M N : TableSystem ι A) : Prop :=
  ∃ K : Fin (Fintype.card ι + 1) → TableSystem ι A, K 0 = M ∧ K (Fin.last _) = N ∧
    ∀ t, E (order t) (K t.castSucc) (K t.succ)

/-! ### Agents -/

/-- The state `x` shows the record `w` on the variables in `S`. -/
abbrev Shows (S : Finset ι) (w x : ∀ i, A i) : Prop :=
  ∀ i ∈ S, x i = w i

/-- The read-out for the record `w` on the variables in `S`: it is `g` in the states that show `w`,
and zero in all others. -/
def readout (g : (∀ i, A i) → ℝ) (S : Finset ι) (w x : ∀ i, A i) : ℝ :=
  if Shows S w x then g x else 0

/-- The read-outs for an agent that sees at most the variables in `O`, if acting is worth `g x` more
than not acting in the state `x`: one for each record on a set of variables in `O`. -/
def readouts (g : (∀ i, A i) → ℝ) (O : Finset ι) : Set ((∀ i, A i) → ℝ) :=
  {h | ∃ S ⊆ O, ∃ w, h = readout g S w}

/-- A task for an agent that sees at most the variables in `O`. The task draws maps `s` for the
variables with the probability `weight s`, and it shows the values of the variables in `shown`. -/
structure MixedTask (A : ι → Type v) [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (O : Finset ι) where
  weight : (∀ i, A i → A i) → ℝ
  weight_law : IsProbVec weight
  shown : Finset ι
  shown_subset : shown ⊆ O

/-- A policy says for each task and each state with which probability the agent acts. This
probability depends only on the values that the task shows. -/
structure Policy (A : ι → Type v) [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (O : Finset ι) where
  act : MixedTask A O → (∀ i, A i) → ℝ
  act_mem : ∀ t x, act t x ∈ Set.Icc 0 1
  act_shown : ∀ t, DependsOn (act t) t.shown

/-- The mean gain in the task `t`, compared with never acting, of an agent that acts with the
probability `act x` in the state `x`. -/
def TableSystem.gain (M : TableSystem ι A) (g : (∀ i, A i) → ℝ) {O : Finset ι} (t : MixedTask A O)
    (act : (∀ i, A i) → ℝ) : ℝ :=
  expectation t.weight fun s => M.meanThrough (fun x => act x * g x) s

/-- The policy `π` loses at most `δ` in every task: under the model `M` no policy gains more than
`δ` more. For `δ = 0` the policy is optimal in every task. -/
def TableSystem.RegretAtMost (M : TableSystem ι A) (g : (∀ i, A i) → ℝ) {O : Finset ι}
    (π : Policy A O) (δ : ℝ) : Prop :=
  ∀ t, ∀ π' : Policy A O, M.gain g t (π'.act t) ≤ M.gain g t (π.act t) + δ

/-- Seeing the variables in `O` never settles the choice: for every record on `O` there are a state
that shows it in which acting is better, and one in which not acting is better. -/
def Unsettled (g : (∀ i, A i) → ℝ) (O : Finset ι) : Prop :=
  ∀ w, (∃ x, Shows O w x ∧ 0 < g x) ∧ ∃ x, Shows O w x ∧ g x < 0

/-- Seeing the variables in `O` never settles the choice, by the margin `m`: for every record on `O`
there are a state that shows it in which acting is better by at least `m`, and one in which not
acting is better by at least `m`. -/
def UnsettledBy (m : ℝ) (g : (∀ i, A i) → ℝ) (O : Finset ι) : Prop :=
  ∀ w, (∃ x, Shows O w x ∧ m ≤ g x) ∧ ∃ x, Shows O w x ∧ g x ≤ -m

/-! ### The statements -/

/-- **When behaviour determines the model.** Let every variable have at least two values. No other
model, with whatever arrows, has the behaviour of `M` if and only if in `M` every variable matters
in every situation. -/
def BehaviourDeterminesModel : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {A : ι → Type v} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] [∀ i, Nontrivial (A i)] (H : Set ((∀ i, A i) → ℝ))
    (M : TableSystem ι A), (∀ N, Close 0 H M N → N = M) ↔ ∀ j x, M.Matters H j x

/-- **All models with the same behaviour.** Two models have the same behaviour if and only if one
gets from one to the other by silent edits, one for each variable. The edits can be made in every
order that lists effects before causes, and there is such an order. -/
def SameBehaviourBySilentEdits : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {A : ι → Type v} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (H : Set ((∀ i, A i) → ℝ)) (M N : TableSystem ι A),
    (Close 0 H M N ↔ ∃ order, ReachedBy (SilentEdit H) order M N) ∧
      (∃ order, M.EffectsFirst order) ∧
        ∀ order, M.EffectsFirst order → Close 0 H M N → ReachedBy (SilentEdit H) order M N

/-- **Errors do not pile up.** Let the behaviour of two models agree up to `η`. Replace the tables
of `M` by those of `N` one after the other, effects before causes. Then all models on the way have
no cycle, and each replacement moves each row by at most `2 η` divided by the influence of its
variable at that moment, however many tables were replaced before. -/
def ErrorsDoNotPileUp : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {A : ι → Type v} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (H : Set ((∀ i, A i) → ℝ)) (M N : TableSystem ι A) (η : ℝ),
    Close η H M N → ∀ order, M.EffectsFirst order → ReachedBy (EditWithin (2 * η) H) order M N

/-- **The factor 2 is needed.** For every factor `r` below 2 there are two models of two yes/no
variables whose behaviour agrees up to some `η > 0`, while in no order of the variables all edits
are within `r η`. -/
def FactorTwoIsNeeded : Prop :=
  ∀ r : ℝ, r < 2 → ∃ (H : Set ((Fin 2 → Bool) → ℝ)) (M N : TableSystem (Fin 2) fun _ => Bool)
    (η : ℝ), 0 < η ∧ Close η H M N ∧ ∀ order, ¬ ReachedBy (EditWithin (r * η) H) order M N

/-- **Strong arrows survive.** Let the behaviour of two models agree up to `η`.

* The rows of the variable `j` in `N` are those of `M` up to `2 η` divided by the influence of `j`,
  unless `N` makes a variable that `j` reaches in `M` a cause of `j`.
* If every arrow of `M` is stronger than errors of the size `2 η`, then `N` has all arrows of `M`.
  So `N` turns no effect into a cause, and the bound holds for all rows of all variables. -/
def StrongArrowsSurvive : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {A : ι → Type v} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (H : Set ((∀ i, A i) → ℝ)) (M N : TableSystem ι A) (η : ℝ),
    Close η H M N →
      (∀ j, (∀ i, M.Reaches j i → ¬ N.Arrow i j) → RowsWithin (2 * η) H j M N) ∧
        (M.ArrowsStrongerThan (2 * η) H →
          (∀ i k, M.Arrow i k → N.Arrow i k) ∧ ∀ j, RowsWithin (2 * η) H j M N)

/-- **The path test.** The variable `j` matters in its situation in `x` if and only if there is a
state `y` with the same situation of `j` in which a path of acting arrows leads from `j` to a
variable `k`, possibly `j` itself, such that some other value of `k` changes some read-out. -/
def PathTest : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {A : ι → Type v} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (H : Set ((∀ i, A i) → ℝ)) (M : TableSystem ι A) (j : ι)
    (x : ∀ i, A i), M.Matters H j x ↔ ∃ y, M.SameSituation j x y ∧
      ∃ k, Relation.ReflTransGen (M.ActsAt y) j k ∧ ∃ h ∈ H, ∃ a, h (Function.update y k a) ≠ h y

/-- **Optimal choices show the means.** Suppose that seeing the variables in `O` never settles the
choice. Then some policy is optimal in every task under both models if and only if the two models
have the same means of all read-outs. -/
def OptimalChoicesShowMeans : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {A : ι → Type v} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (g : (∀ i, A i) → ℝ) (O : Finset ι) (M N : TableSystem ι A),
    Unsettled g O →
      ((∃ π : Policy A O, M.RegretAtMost g π 0 ∧ N.RegretAtMost g π 0) ↔
        Close 0 (readouts g O) M N)

/-- **Good choices show the means approximately.** Let acting be worth at most 1 more or less than
not acting, and suppose that seeing the variables in `O` never settles the choice, by the margin
`m`. If some policy loses at most `δ` in every task under both models, then the means of all
read-outs agree up to `4 (1 + 1 / m) δ`. -/
def GoodChoicesShowMeans : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {A : ι → Type v} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (g : (∀ i, A i) → ℝ) (O : Finset ι) (M N : TableSystem ι A)
    (m δ : ℝ), 0 < m → (∀ x, |g x| ≤ 1) → UnsettledBy m g O →
      (∃ π : Policy A O, M.RegretAtMost g π δ ∧ N.RegretAtMost g π δ) →
        Close (4 * (1 + 1 / m) * δ) (readouts g O) M N

/-- **What an agent reveals.** Acting is worth `g x` more than not acting in the state `x`, and the
agent sees at most the variables in `O`. Every variable has at least two values.

* *An optimal agent.* Suppose that seeing the variables in `O` never settles the choice, and that
  the policy `π` is optimal in every task under the model `M`. Then `π` is optimal in every task
  under no other model if and only if every variable matters in every situation.
* *An agent with small regret.* Let `|g| ≤ 1`, suppose that seeing the variables in `O` never
  settles the choice, by the margin `m`, and let `π` lose at most `δ` in every task under `M` and
  under `N`. Put `ε = 8 (1 + 1 / m) δ`. One gets from `M` to `N` by replacing one table after the
  other, effects before causes, and each replacement moves each row by at most `ε` divided by the
  influence of its variable at that moment. The rows of a variable `j` in `N` are those of `M` up to
  `ε` divided by the influence of `j` in `M`, unless `N` makes a variable that `j` reaches in `M` a
  cause of `j`. If every arrow of `M` is stronger than errors of the size `ε`, then `N` has all
  arrows of `M`, and the bound holds for all rows. -/
def AgentsRevealTheirModel : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {A : ι → Type v} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] [∀ i, Nontrivial (A i)] (g : (∀ i, A i) → ℝ) (O : Finset ι)
    (M : TableSystem ι A) (π : Policy A O),
    (Unsettled g O → M.RegretAtMost g π 0 →
      ((∀ N : TableSystem ι A, N.RegretAtMost g π 0 → N = M) ↔
        ∀ j x, M.Matters (readouts g O) j x)) ∧
    ∀ m δ ε : ℝ, 0 < m → ε = 8 * (1 + 1 / m) * δ → (∀ x, |g x| ≤ 1) → UnsettledBy m g O →
      M.RegretAtMost g π δ → ∀ N : TableSystem ι A, N.RegretAtMost g π δ →
        (∀ order, M.EffectsFirst order →
          ReachedBy (EditWithin ε (readouts g O)) order M N) ∧
        (∀ j, (∀ i, M.Reaches j i → ¬ N.Arrow i j) → RowsWithin ε (readouts g O) j M N) ∧
        (M.ArrowsStrongerThan ε (readouts g O) →
          (∀ i k, M.Arrow i k → N.Arrow i k) ∧ ∀ j, RowsWithin ε (readouts g O) j M N)

end ChoicesCausalModels.Causal.WorldModels
