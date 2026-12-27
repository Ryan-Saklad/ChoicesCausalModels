module

public import ChoicesCausalModels.Causal.WorldModels.WorldModelsStatement
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-! # Statements: path reversal, unknown payoffs, and Boltzmann policies

Extensions of the behavioural identifiability theory for `TableSystem` models:

* `NeverOnlyTheDirection`: if two models have the same behaviour and distinct variables `i` and `k`
  reach each other in opposite directions in the two models, then some model with the same
  behaviour has neither variable reaching the other.
* `UnknownPayoffExact` and `UnknownPayoffApproximate`: dropping knowledge of the payoff `g` leaves
  exact identifiability untouched up to positive scaling of `g`, and under regret at most `δ`
  recovers the scaled payoff up to `(1 + 1 / m) * (1 + √C_max)^2 * δ` and transfers all
  approximate table-recovery bounds directly.
* `SoftmaxNoObs`: for Boltzmann policies with no observations (`O = ∅`), pure interventions alone
  identify `β * g` and the behavioural equivalence class under `g`, with explicit quantitative
  stability via `4 * cosh (β_max / 2) ^ 2 * ε / β`.
* `SoftmaxPureFailsWithObs`: with observations (`O ≠ ∅`), pure interventions alone fail even for
  two binary variables, known `β`, and `g (x, y) = 2 y - 1`.
* `SoftmaxTwoAnchors`: with observations and an anchor spread `Δ > 0`, deterministic pure tasks
  and two 50/50 anchor mixtures per pure intervention and record recover `β * g` and the augmented
  read-out family `readoutsPlus g O`, both exactly and quantitatively with tolerance
  `16 * γ / (Δ * β)` (improving to `8 * γ / (Δ * β)` when `g` and `β` are known).
-/

namespace ChoicesCausalModels.Causal.WorldModels

open ChoicesCausalModels.Foundations.Decision (expectation)
open ChoicesCausalModels.Foundations.Probability (IsProbVec isProbVec_dirac)
open TableSystem

universe u v

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {A : ι → Type v} [∀ i, Fintype (A i)]
  [∀ i, DecidableEq (A i)]

/-! ### Auxiliary definitions for Boltzmann policies and anchor mixtures -/

/-- Table recovery at tolerance `ε` for the read-outs `H`: one reaches `N` from `M` by
effects-before-causes edits within `ε`, rows of variables without reversed reachability in `N`
stay within `ε` divided by their influence in `M`, and if every arrow of `M` is stronger than `ε`
then `N` has all arrows of `M` and the row bound holds for every variable. -/
def TableRecovery (ε : ℝ) (H : Set ((∀ i, A i) → ℝ)) (M N : TableSystem ι A) : Prop :=
  (∀ order, M.EffectsFirst order → ReachedBy (EditWithin ε H) order M N) ∧
    (∀ j, (∀ i, M.Reaches j i → ¬ N.Arrow i j) → RowsWithin ε H j M N) ∧
    (M.ArrowsStrongerThan ε H →
      (∀ i k, M.Arrow i k → N.Arrow i k) ∧ ∀ j, RowsWithin ε H j M N)

namespace TableSystem

/-- The probability that the task `t` shows the record `w` on `t.shown`. -/
def recordProb (M : TableSystem ι A) {O : Finset ι} (t : MixedTask A O) (w : ∀ i, A i) : ℝ :=
  expectation t.weight fun s => M.meanThrough (readout (fun _ => 1) t.shown w) s

/-- The expected gain contributed by the record `w` on `t.shown` in the task `t`. -/
def recordGain (M : TableSystem ι A) (g : (∀ i, A i) → ℝ) {O : Finset ι} (t : MixedTask A O)
    (w : ∀ i, A i) : ℝ :=
  expectation t.weight fun s => M.meanThrough (readout g t.shown w) s

/-- The conditional mean of `g` given the record `w` on `t.shown` in the task `t`. -/
noncomputable def recordCondMean (M : TableSystem ι A) (g : (∀ i, A i) → ℝ) {O : Finset ι}
    (t : MixedTask A O) (w : ∀ i, A i) : ℝ :=
  M.recordGain g t w / M.recordProb t w

/-- The action probability of a Boltzmann policy with model `M`, payoff `g`, and inverse
temperature `β` upon seeing the record `w` on `t.shown` in the task `t`. -/
noncomputable def boltzmannAct (M : TableSystem ι A) (g : (∀ i, A i) → ℝ) (β : ℝ) {O : Finset ι}
    (t : MixedTask A O) (w : ∀ i, A i) : ℝ :=
  Real.sigmoid (β * M.recordCondMean g t w)

/-- The action probability of a Boltzmann policy with no observations on the pure intervention `s`.
-/
noncomputable def boltzmannPureAct (M : TableSystem ι A) (g : (∀ i, A i) → ℝ) (β : ℝ)
    (s : ∀ i, A i → A i) : ℝ :=
  Real.sigmoid (β * M.meanThrough g s)

end TableSystem

/-- The constant policy acting with probability `p` in every task and every state. -/
def constPolicy (O : Finset ι) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) : Policy A O where
  act _ _ := p
  act_mem _ _ := hp
  act_shown _ _ _ _ := rfl

/-- The pure intervention task applying the maps `s` and showing the variables in `S`. -/
def pureTask (s : ∀ i, A i → A i) {O S : Finset ι} (hS : S ⊆ O) : MixedTask A O where
  weight s' := if s' = s then 1 else 0
  weight_law := isProbVec_dirac s
  shown := S
  shown_subset := hS

/-- The deterministic pure task setting every variable `i` to `x i` and showing nothing. -/
def detPureTask (x : ∀ i, A i) (O : Finset ι) : MixedTask A O :=
  pureTask (fun i _ => x i) (Finset.empty_subset O)

/-- The 50/50 mixture of the pure intervention `s` with setting all variables to `z`, showing the
variables in `S`. -/
noncomputable def halfAnchorTask (s : ∀ i, A i → A i) (z : ∀ i, A i) {O S : Finset ι}
    (hS : S ⊆ O) : MixedTask A O where
  weight s' := (1 / 2 : ℝ) * (if s' = s then 1 else 0) +
    (1 - (1 / 2 : ℝ)) * (if s' = (fun i _ => z i) then 1 else 0)
  weight_law := (isProbVec_dirac s).mix (isProbVec_dirac _)
    (div_nonneg zero_le_one zero_le_two) ((div_le_one zero_lt_two).2 one_le_two)
  shown := S
  shown_subset := hS

/-- The augmented read-out family `H_+ = H ∪ {1_{x_V = v} : V ⊆ O, v}` containing both the payoff
read-outs and the record indicators. -/
def readoutsPlus (g : (∀ i, A i) → ℝ) (O : Finset ι) : Set ((∀ i, A i) → ℝ) :=
  readouts g O ∪ readouts (fun _ => 1) O

/-- The anchor functions `z₁` and `z₂` assign to every record `w` on `O` two states showing `w`
whose payoffs differ by at least `Δ`. -/
def HasAnchors (Δ : ℝ) (g : (∀ i, A i) → ℝ) (O : Finset ι)
    (z₁ z₂ : (∀ i, A i) → (∀ i, A i)) : Prop :=
  ∀ w, Shows O w (z₁ w) ∧ Shows O w (z₂ w) ∧ Δ ≤ g (z₁ w) - g (z₂ w)

/-! ### The statements -/

/-- **Never only the direction.** Let `M` and `N` have the same behaviour. If `i` reaches `k` in
`M` and `k` reaches `i` in `N`, where `i ≠ k`, then some model with this behaviour has neither `i`
reaching `k` nor `k` reaching `i`. -/
def NeverOnlyTheDirection : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {A : ι → Type v} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (H : Set ((∀ i, A i) → ℝ)) (M N : TableSystem ι A) (i k : ι),
    Close 0 H M N → M.Reaches i k → N.Reaches k i → i ≠ k →
      ∃ K : TableSystem ι A, Close 0 H M K ∧ ¬ K.Reaches i k ∧ ¬ K.Reaches k i

/-- **Unknown payoffs, exact recovery.** If `g` has constant sign, a constant policy is optimal in
every task for every model. Otherwise, when seeing never settles the choice for either `g` or `g'`,
some policy is optimal in every task under both `(M, g)` and `(N, g')` if and only if `g' = c * g`
for some `c > 0` and `M` and `N` have the same behaviour under `g`. -/
def UnknownPayoffExact : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {A : ι → Type v} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (g g' : (∀ i, A i) → ℝ) (O : Finset ι) (M N : TableSystem ι A),
    (((∀ x, 0 ≤ g x) ∨ (∀ x, g x ≤ 0)) →
      ∃ p : ℝ, ∃ hp : p ∈ Set.Icc (0 : ℝ) 1, ∀ K : TableSystem ι A,
        K.RegretAtMost g (constPolicy O p hp) 0) ∧
    (Unsettled g O → Unsettled g' O →
      ((∃ π : Policy A O, M.RegretAtMost g π 0 ∧ N.RegretAtMost g' π 0) ↔
        ∃ c : ℝ, 0 < c ∧ g' = (fun x => c * g x) ∧ Close 0 (readouts g O) M N))

/-- **Unknown payoffs, approximate recovery.** Suppose `|g| ≤ 1`, `|g'| ≤ 1`, and seeing never
settles the choice by margin `m ∈ (0, 1]` for both `g` and `g'`. For `δ < m / 2`, put
`C_max = (1 + 2 δ) / (m - 2 δ)` and `η₀ = (1 + 1 / m) * (1 + √C_max)^2 * δ`. If a policy loses at
most `δ` in every task under both `(M, g)` and `(N, g')`, then some `c ∈ [C_max⁻¹, C_max]`
satisfies `|g x - c * g' x| ≤ η₀` for every state `x`, the same policy loses at most
`δ̃ = max δ (c * δ + η₀)` under both `(M, g)` and `(N, g)`, the behaviours under `g` agree up to
`4 * (1 + 1 / m) * δ̃`, and table recovery holds at `8 * (1 + 1 / m) * δ̃`. -/
def UnknownPayoffApproximate : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {A : ι → Type v} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (g g' : (∀ i, A i) → ℝ) (O : Finset ι) (M N : TableSystem ι A)
    (π : Policy A O) (m δ : ℝ),
    0 < m → m ≤ 1 → δ < m / 2 → (∀ x, |g x| ≤ 1) → (∀ x, |g' x| ≤ 1) →
      UnsettledBy m g O → UnsettledBy m g' O →
      M.RegretAtMost g π δ → N.RegretAtMost g' π δ →
      let Cmax := (1 + 2 * δ) / (m - 2 * δ)
      let η₀ := (1 + 1 / m) * (1 + Real.sqrt Cmax) ^ 2 * δ
      ∃ c : ℝ, c ∈ Set.Icc Cmax⁻¹ Cmax ∧ (∀ x, |g x - c * g' x| ≤ η₀) ∧
        let δ' := max δ (c * δ + η₀)
        M.RegretAtMost g π δ' ∧ N.RegretAtMost g π δ' ∧
          Close (4 * (1 + 1 / m) * δ') (readouts g O) M N ∧
          TableRecovery (8 * (1 + 1 / m) * δ') (readouts g O) M N

/-- **Boltzmann policies with no observations.** With `O = ∅` and positive inverse temperatures
`β, β'`, two Boltzmann policies agree on every pure intervention if and only if `β' * g' = β * g`
and the two models have the same behaviour under `g`; if `g' = g` is nonzero, then `β' = β`.
Quantitatively, for `|g|, |g'| ≤ 1` and `β, β' ≤ β_max`, agreement within `ε` on all pure
interventions gives `|g x - (β' / β) * g' x| ≤ γ / β`, behavioural agreement up to `2 * γ / β`
(or `γ / β` when `g' = g` and `β' = β`), and table recovery at twice the behavioural error, where
`γ = 4 * cosh (β_max / 2) ^ 2 * ε`. -/
def SoftmaxNoObs : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {A : ι → Type v} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (g g' : (∀ i, A i) → ℝ) (M N : TableSystem ι A) (β β' : ℝ),
    0 < β → 0 < β' →
      (((∀ s, M.boltzmannPureAct g β s = N.boltzmannPureAct g' β' s) ↔
          (∀ x, β' * g' x = β * g x) ∧ Close 0 (readouts g ∅) M N) ∧
        (g' = g → (∃ x, g x ≠ 0) →
          (∀ s, M.boltzmannPureAct g β s = N.boltzmannPureAct g β' s) → β' = β) ∧
        ∀ βmax ε : ℝ, β ≤ βmax → β' ≤ βmax → (∀ x, |g x| ≤ 1) → (∀ x, |g' x| ≤ 1) →
          (∀ s, |M.boltzmannPureAct g β s - N.boltzmannPureAct g' β' s| ≤ ε) →
          let γ := 4 * Real.cosh (βmax / 2) ^ 2 * ε
          (∀ x, |g x - (β' / β) * g' x| ≤ γ / β) ∧
            Close (2 * γ / β) (readouts g ∅) M N ∧
            TableRecovery (2 * (2 * γ / β)) (readouts g ∅) M N ∧
            (g' = g → β' = β →
              Close (γ / β) (readouts g ∅) M N ∧
                TableRecovery (2 * (γ / β)) (readouts g ∅) M N))

/-- **Pure interventions fail with observations.** On two binary variables with `O = {0}` and
`g (x, y) = 2 y - 1`, there exist two models with different tables for variable `0` whose
Boltzmann policies have identical positive-probability records and identical action probabilities
on every pure intervention for every inverse temperature `β`, while their behaviours under
`readouts g O` differ. -/
def SoftmaxPureFailsWithObs : Prop :=
  let O : Finset (Fin 2) := {0}
  let g : (Fin 2 → Bool) → ℝ := fun x => if x 1 then 1 else -1
  ∃ M N : TableSystem (Fin 2) (fun _ => Bool),
    M.row 0 ≠ N.row 0 ∧
      (∀ (β : ℝ) (S : Finset (Fin 2)) (hS : S ⊆ O) (s : ∀ _ : Fin 2, Bool → Bool)
        (w : Fin 2 → Bool),
        (0 < M.recordProb (pureTask s hS) w ↔ 0 < N.recordProb (pureTask s hS) w) ∧
          M.boltzmannAct g β (pureTask s hS) w = N.boltzmannAct g β (pureTask s hS) w) ∧
      ¬ Close 0 (readouts g O) M N

/-- **Boltzmann policies with observations via two 50/50 anchor mixtures.** Under anchor spread
`Δ > 0` given by `z₁, z₂`, two Boltzmann policies with positive inverse temperatures `β, β'`
agree on all deterministic pure tasks (`V = ∅`) and on record `w` of the two 50/50 anchor
mixtures for every `(s, S ⊆ O, w)` if and only if `β' * g' = β * g` and `M, N` have the same
behaviour on `readoutsPlus g O` (which implies the same behaviour on `readouts g O` and identical
Boltzmann policies on every mixed task). Quantitatively, for `|g|, |g'| ≤ 1` and `β, β' ≤ β_max`,
agreement within `ε` on those tasks yields `|g x - (β' / β) * g' x| ≤ γ / β`, agreement on
`readoutsPlus g O` (and `readouts g O`) up to `η = 16 * γ / (Δ * β)`, and table recovery at
`2 * η`; when `g' = g` and `β' = β`, agreement on the two 50/50 anchor mixtures alone yields
`η = 8 * γ / (Δ * β)` and table recovery at `2 * η`, where `γ = 4 * cosh (β_max / 2) ^ 2 * ε`. -/
def SoftmaxTwoAnchors : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {A : ι → Type v} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (g g' : (∀ i, A i) → ℝ) (O : Finset ι) (M N : TableSystem ι A)
    (β β' Δ : ℝ) (z₁ z₂ : (∀ i, A i) → (∀ i, A i)),
    0 < β → 0 < β' → 0 < Δ → HasAnchors Δ g O z₁ z₂ →
      ((((∀ x, M.boltzmannAct g β (detPureTask x O) x =
            N.boltzmannAct g' β' (detPureTask x O) x) ∧
          ∀ (S : Finset ι) (hS : S ⊆ O) (s : ∀ i, A i → A i) (w : ∀ i, A i),
            M.boltzmannAct g β (halfAnchorTask s (z₁ w) hS) w =
              N.boltzmannAct g' β' (halfAnchorTask s (z₁ w) hS) w ∧
            M.boltzmannAct g β (halfAnchorTask s (z₂ w) hS) w =
              N.boltzmannAct g' β' (halfAnchorTask s (z₂ w) hS) w) ↔
          (∀ x, β' * g' x = β * g x) ∧ Close 0 (readoutsPlus g O) M N) ∧
        (((∀ x, β' * g' x = β * g x) ∧ Close 0 (readoutsPlus g O) M N) →
          Close 0 (readouts g O) M N ∧
            ∀ (t : MixedTask A O) (w : ∀ i, A i),
              M.recordProb t w = N.recordProb t w ∧
                M.boltzmannAct g β t w = N.boltzmannAct g' β' t w) ∧
        ∀ βmax ε : ℝ, β ≤ βmax → β' ≤ βmax → (∀ x, |g x| ≤ 1) → (∀ x, |g' x| ≤ 1) →
          let γ := 4 * Real.cosh (βmax / 2) ^ 2 * ε
          (((∀ x, |M.boltzmannAct g β (detPureTask x O) x -
              N.boltzmannAct g' β' (detPureTask x O) x| ≤ ε) ∧
            ∀ (S : Finset ι) (hS : S ⊆ O) (s : ∀ i, A i → A i) (w : ∀ i, A i),
              |M.boltzmannAct g β (halfAnchorTask s (z₁ w) hS) w -
                N.boltzmannAct g' β' (halfAnchorTask s (z₁ w) hS) w| ≤ ε ∧
              |M.boltzmannAct g β (halfAnchorTask s (z₂ w) hS) w -
                N.boltzmannAct g' β' (halfAnchorTask s (z₂ w) hS) w| ≤ ε) →
            let η := 16 * γ / (Δ * β)
            (∀ x, |g x - (β' / β) * g' x| ≤ γ / β) ∧
              Close η (readoutsPlus g O) M N ∧ Close η (readouts g O) M N ∧
              TableRecovery (2 * η) (readoutsPlus g O) M N) ∧
          (g' = g → β' = β →
            (∀ (S : Finset ι) (hS : S ⊆ O) (s : ∀ i, A i → A i) (w : ∀ i, A i),
              |M.boltzmannAct g β (halfAnchorTask s (z₁ w) hS) w -
                N.boltzmannAct g β (halfAnchorTask s (z₁ w) hS) w| ≤ ε ∧
              |M.boltzmannAct g β (halfAnchorTask s (z₂ w) hS) w -
                N.boltzmannAct g β (halfAnchorTask s (z₂ w) hS) w| ≤ ε) →
            let η := 8 * γ / (Δ * β)
            Close η (readoutsPlus g O) M N ∧ Close η (readouts g O) M N ∧
              TableRecovery (2 * η) (readoutsPlus g O) M N))

end ChoicesCausalModels.Causal.WorldModels
