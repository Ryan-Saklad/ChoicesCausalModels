module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Function.DependsOn
public import Mathlib.Logic.Relation
public import ChoicesCausalModels.Causal.WorldModels.Choices
public import ChoicesCausalModels.Causal.WorldModels.Examples.TwoKeys
public import ChoicesCausalModels.Causal.WorldModels.Measurements
public import ChoicesCausalModels.Causal.WorldModels.PathTest
public import ChoicesCausalModels.Causal.WorldModels.SameBehaviour
public import ChoicesCausalModels.Causal.WorldModels.UnknownPayoffSoftmax

/-! # Solutions: which causal models give the same choices?

The definitions match `Challenge.lean` identically. The private bridge transfers each of the
nineteen principal statements (Example 1, Theorem 2, Corollary 3, Theorem 6, Theorem 7, Theorem 8,
Proposition 9, Theorem 10, Theorem 12, Proposition 13, Example 14, Theorem 15, and Corollary 16 of
the manuscript) from the standalone `ChoicesCausalModels.Causal.WorldModels` development. -/

@[expose] public section

namespace ChoicesCausalModels.Main

open Finset

universe u v

/-! ## Shared definitions (matching Challenge.lean) -/

/-- A directed parent map on `ι` is acyclic if every parent has strictly smaller rank. -/
def Acyclic {ι : Type u} (parents : ι → Finset ι) : Prop :=
  ∃ rank : ι → ℕ, ∀ i, ∀ j ∈ parents i, rank j < rank i

/-- Finite probability vector on `α`. -/
def IsProbVec {α : Type*} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

/-- Finite expectation of `f` under weights `w`. -/
def expectation {α : Type*} [Fintype α] (w f : α → ℝ) : ℝ :=
  ∑ a, w a * f a

/-- Pushforward mass of `p` along `f`. -/
def pushMass {X A : Type*} [Fintype X] [DecidableEq A] (f : X → A) (p : X → ℝ) (a : A) : ℝ :=
  ∑ i, if f i = a then p i else 0

/-- Total variation distance between two finite real vectors. -/
noncomputable def totalVariation {Y : Type*} [Fintype Y] (p q : Y → ℝ) : ℝ :=
  (∑ y, |p y - q y|) / 2

/-- Finite acyclic causal model giving a conditional probability row for each variable. -/
@[ext]
structure TableSystem (ι : Type u) (A : ι → Type v) [∀ i, Fintype (A i)] where
  row : ∀ i, (∀ j, A j) → A i → ℝ
  row_law : ∀ i x, IsProbVec (row i x)
  acyclic : ∃ causes : ι → Finset ι, Acyclic causes ∧ ∀ i, DependsOn (row i) (causes i)

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {A : ι → Type v} [∀ i, Fintype (A i)]
  [∀ i, DecidableEq (A i)]

namespace TableSystem

/-- State probability when each variable `i` passes through the map `s i`. -/
def lawThrough (M : TableSystem ι A) (s : ∀ i, A i → A i) (x : ∀ i, A i) : ℝ :=
  ∏ i, pushMass (s i) (M.row i x) (x i)

/-- Mean of readout `h` under variable maps `s`. -/
def meanThrough (M : TableSystem ι A) (h : (∀ i, A i) → ℝ) (s : ∀ i, A i → A i) : ℝ :=
  expectation (M.lawThrough s) h

/-- Arrow `i → k` acts at state `x`. -/
def ActsAt (M : TableSystem ι A) (x : ∀ i, A i) (i k : ι) : Prop :=
  ∃ a, M.row k (Function.update x i a) ≠ M.row k x

/-- There is a causal arrow `i → k` in `M`. -/
def Arrow (M : TableSystem ι A) (i k : ι) : Prop :=
  ∃ x, M.ActsAt x i k

/-- Variable `j` reaches `i` along zero or more causal arrows. -/
def Reaches (M : TableSystem ι A) (j i : ι) : Prop :=
  Relation.ReflTransGen M.Arrow j i

/-- States `x` and `y` agree on all variables not reached by `j`. -/
def SameSituation (M : TableSystem ι A) (j : ι) (x y : ∀ i, A i) : Prop :=
  ∀ i, ¬ M.Reaches j i → y i = x i

/-- Maps `s` fix all variables not reached by `j` to their values in `x`. -/
def Reads (M : TableSystem ι A) (j : ι) (x : ∀ i, A i) (s : ∀ i, A i → A i) : Prop :=
  ∀ i, ¬ M.Reaches j i → s i = fun _ => x i

/-- Influence of `j` in situation `x` is at least `c` for readouts `H`. -/
def InfluenceAtLeast (M : TableSystem ι A) (H : Set ((∀ i, A i) → ℝ)) (j : ι) (x : ∀ i, A i)
    (c : ℝ) : Prop :=
  ∃ h ∈ H, ∃ s, M.Reads j x s ∧ ∃ a b,
    c ≤ M.meanThrough h (Function.update s j fun _ => a) -
      M.meanThrough h (Function.update s j fun _ => b)

/-- Variable `j` matters in situation `x` for readouts `H`. -/
def Matters (M : TableSystem ι A) (H : Set ((∀ i, A i) → ℝ)) (j : ι) (x : ∀ i, A i) : Prop :=
  ∃ h ∈ H, ∃ s, M.Reads j x s ∧ ∃ a b,
    M.meanThrough h (Function.update s j fun _ => a) ≠
      M.meanThrough h (Function.update s j fun _ => b)

/-- Order listing effects strictly before causes. -/
def EffectsFirst (M : TableSystem ι A) (order : Fin (Fintype.card ι) ≃ ι) : Prop :=
  ∀ i k, M.Arrow i k → order.symm k < order.symm i

/-- Every arrow `i → k` exceeds the total-variation error bound at size `ε`. -/
def ArrowsStrongerThan (ε : ℝ) (H : Set ((∀ i, A i) → ℝ)) (M : TableSystem ι A) : Prop :=
  ∀ i k, M.Arrow i k → ∃ x a c c', 0 < c ∧ 0 < c' ∧
    M.InfluenceAtLeast H k x c ∧ M.InfluenceAtLeast H k (Function.update x i a) c' ∧
      ε / c + ε / c' < totalVariation (M.row k x) (M.row k (Function.update x i a))

end TableSystem

open TableSystem

/-- Models `M` and `N` agree on all readout means in `H` within `η` under all maps. -/
def Close (η : ℝ) (H : Set ((∀ i, A i) → ℝ)) (M N : TableSystem ι A) : Prop :=
  ∀ h ∈ H, ∀ s, |M.meanThrough h s - N.meanThrough h s| ≤ η

/-- Every row of variable `j` moves in total variation by at most `ε / c` at influence `c`. -/
def RowsWithin (ε : ℝ) (H : Set ((∀ i, A i) → ℝ)) (j : ι) (M N : TableSystem ι A) : Prop :=
  ∀ x c, 0 < c → M.InfluenceAtLeast H j x c → totalVariation (M.row j x) (N.row j x) ≤ ε / c

/-- Silent edit of variable `j`: changes only rows of `j` where `j` does not matter. -/
def SilentEdit (H : Set ((∀ i, A i) → ℝ)) (j : ι) (M N : TableSystem ι A) : Prop :=
  (∀ i, i ≠ j → N.row i = M.row i) ∧ ∀ x, M.Matters H j x → N.row j x = M.row j x

/-- Approximate edit of variable `j` within `ε`. -/
def EditWithin (ε : ℝ) (H : Set ((∀ i, A i) → ℝ)) (j : ι) (M N : TableSystem ι A) : Prop :=
  (∀ i, i ≠ j → N.row i = M.row i) ∧ RowsWithin ε H j M N

/-- Model `N` is reached from `M` by editing one variable at a time in the given order. -/
def ReachedBy (E : ι → TableSystem ι A → TableSystem ι A → Prop)
    (order : Fin (Fintype.card ι) ≃ ι) (M N : TableSystem ι A) : Prop :=
  ∃ K : Fin (Fintype.card ι + 1) → TableSystem ι A, K 0 = M ∧ K (Fin.last _) = N ∧
    ∀ t, E (order t) (K t.castSucc) (K t.succ)

/-- Combined edit-chain, direct row-bound, and arrow-preservation recovery at tolerance `ε`. -/
def TableRecovery (ε : ℝ) (H : Set ((∀ i, A i) → ℝ)) (M N : TableSystem ι A) : Prop :=
  (∀ order, M.EffectsFirst order → ReachedBy (EditWithin ε H) order M N) ∧
    (∀ j, (∀ i, M.Reaches j i → ¬ N.Arrow i j) → RowsWithin ε H j M N) ∧
    (M.ArrowsStrongerThan ε H →
      (∀ i k, M.Arrow i k → N.Arrow i k) ∧ ∀ j, RowsWithin ε H j M N)

/-- State `x` agrees with record `w` on `S`. -/
abbrev Shows (S : Finset ι) (w x : ∀ i, A i) : Prop :=
  ∀ i ∈ S, x i = w i

/-- Readout equal to `g x` when `x` shows `w` on `S` and `0` otherwise. -/
def readout (g : (∀ i, A i) → ℝ) (S : Finset ι) (w x : ∀ i, A i) : ℝ :=
  if Shows S w x then g x else 0

/-- Family of record readouts available to an agent observing at most `O`. -/
def readouts (g : (∀ i, A i) → ℝ) (O : Finset ι) : Set ((∀ i, A i) → ℝ) :=
  {h | ∃ S ⊆ O, ∃ w, h = readout g S w}

/-- Augmented readouts combining payoff record readouts and record indicators. -/
def readoutsPlus (g : (∀ i, A i) → ℝ) (O : Finset ι) : Set ((∀ i, A i) → ℝ) :=
  readouts g O ∪ readouts (fun _ => 1) O

/-- At least one readout in `H` changes on changing coordinate `j` of `x`. -/
def SensitiveTo (H : Set ((∀ i, A i) → ℝ)) (j : ι) (x : ∀ i, A i) : Prop :=
  ∃ h ∈ H, ∃ a, h (Function.update x j a) ≠ h x

/-- Readouts `H` supplemented with single-coordinate marginal indicators for `S`. -/
def measuredReadouts (H : Set ((∀ i, A i) → ℝ)) (S : Set ι) : Set ((∀ i, A i) → ℝ) :=
  H ∪ {h | ∃ i ∈ S, ∃ w, h = readout (fun _ => 1) {i} w}

/-- Coordinates with a situation in which no extension is sensitive or has an acting arrow out. -/
def TableSystem.neededMarginals (M : TableSystem ι A) (H : Set ((∀ i, A i) → ℝ)) : Set ι :=
  {j | ∃ x, ∀ y, M.SameSituation j x y → ¬ SensitiveTo H j y ∧ ∀ k, ¬ M.ActsAt y j k}

/-- Coordinates with an assignment of all other coordinates on which every readout is constant. -/
def flatCoordinates (H : Set ((∀ i, A i) → ℝ)) : Set ι :=
  {j | ∃ x, ¬ SensitiveTo H j x}

/-- Mixed interventional task revealing a subset `shown ⊆ O`. -/
structure MixedTask (A : ι → Type v) [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (O : Finset ι) where
  weight : (∀ i, A i → A i) → ℝ
  weight_law : IsProbVec weight
  shown : Finset ι
  shown_subset : shown ⊆ O

/-- Randomized policy deciding whether to act based only on `t.shown`. -/
structure Policy (A : ι → Type v) [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (O : Finset ι) where
  act : MixedTask A O → (∀ i, A i) → ℝ
  act_mem : ∀ t x, act t x ∈ Set.Icc 0 1
  act_shown : ∀ t, DependsOn (act t) t.shown

/-- Constant policy acting with probability `p` in every task and state. -/
def constPolicy (O : Finset ι) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) : Policy A O where
  act _ _ := p
  act_mem _ _ := hp
  act_shown _ _ _ _ := rfl

/-- Pure interventional task applying maps `s` and showing variables `S ⊆ O`. -/
def pureTask (s : ∀ i, A i → A i) {O S : Finset ι} (hS : S ⊆ O) : MixedTask A O where
  weight s' := if s' = s then 1 else 0
  weight_law := ⟨fun s' => by dsimp only; split_ifs <;> [exact zero_le_one; exact le_rfl], by simp⟩
  shown := S
  shown_subset := hS

/-- Deterministic pure task fixing every coordinate to `x` and showing nothing. -/
def detPureTask (x : ∀ i, A i) (O : Finset ι) : MixedTask A O :=
  pureTask (fun i _ => x i) (Finset.empty_subset O)

/-- Equal-weight mixture of pure profile `s` and forced state `z`, showing variables `S ⊆ O`. -/
noncomputable def halfAnchorTask (s : ∀ i, A i → A i) (z : ∀ i, A i) {O S : Finset ι}
    (hS : S ⊆ O) : MixedTask A O where
  weight s' := (1 / 2 : ℝ) * (if s' = s then 1 else 0) +
    (1 - (1 / 2 : ℝ)) * (if s' = (fun i _ => z i) then 1 else 0)
  weight_law := by
    have h0 : (0 : ℝ) ≤ 1 / 2 := div_nonneg zero_le_one zero_le_two
    have h1 : (0 : ℝ) ≤ 1 - 1 / 2 := sub_nonneg.2 ((div_le_one zero_lt_two).2 one_le_two)
    refine ⟨fun s' => add_nonneg
      (mul_nonneg h0 (by split_ifs <;> [exact zero_le_one; exact le_rfl]))
      (mul_nonneg h1 (by split_ifs <;> [exact zero_le_one; exact le_rfl])), ?_⟩
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    simp [add_sub_cancel]
  shown := S
  shown_subset := hS

/-- Expected gain of action probability `act` over never acting in task `t`. -/
def TableSystem.gain (M : TableSystem ι A) (g : (∀ i, A i) → ℝ) {O : Finset ι} (t : MixedTask A O)
    (act : (∀ i, A i) → ℝ) : ℝ :=
  expectation t.weight fun s => M.meanThrough (fun x => act x * g x) s

/-- Policy `π` has regret at most `δ` in every mixed task under `M`. -/
def TableSystem.RegretAtMost (M : TableSystem ι A) (g : (∀ i, A i) → ℝ) {O : Finset ι}
    (π : Policy A O) (δ : ℝ) : Prop :=
  ∀ t, ∀ π' : Policy A O, M.gain g t (π'.act t) ≤ M.gain g t (π.act t) + δ

/-- Probability that task `t` displays record `w` on `t.shown`. -/
def TableSystem.recordProb (M : TableSystem ι A) {O : Finset ι} (t : MixedTask A O)
    (w : ∀ i, A i) : ℝ :=
  expectation t.weight fun s => M.meanThrough (readout (fun _ => 1) t.shown w) s

/-- Expected gain contributed by record `w` on `t.shown` in task `t`. -/
def TableSystem.recordGain (M : TableSystem ι A) (g : (∀ i, A i) → ℝ) {O : Finset ι}
    (t : MixedTask A O) (w : ∀ i, A i) : ℝ :=
  expectation t.weight fun s => M.meanThrough (readout g t.shown w) s

/-- Conditional mean of `g` given record `w` on `t.shown` in task `t`. -/
noncomputable def TableSystem.recordCondMean (M : TableSystem ι A) (g : (∀ i, A i) → ℝ)
    {O : Finset ι} (t : MixedTask A O) (w : ∀ i, A i) : ℝ :=
  M.recordGain g t w / M.recordProb t w

/-- Binary logit action probability for `(M, g, β)` on seeing record `w` in task `t`. -/
noncomputable def TableSystem.boltzmannAct (M : TableSystem ι A) (g : (∀ i, A i) → ℝ) (β : ℝ)
    {O : Finset ι} (t : MixedTask A O) (w : ∀ i, A i) : ℝ :=
  Real.sigmoid (β * M.recordCondMean g t w)

/-- Binary logit action probability with no observations on pure profile `s`. -/
noncomputable def TableSystem.boltzmannPureAct (M : TableSystem ι A) (g : (∀ i, A i) → ℝ) (β : ℝ)
    (s : ∀ i, A i → A i) : ℝ :=
  Real.sigmoid (β * M.meanThrough g s)

/-- Every record on `O` admits states where acting strictly gains and strictly loses. -/
def Unsettled (g : (∀ i, A i) → ℝ) (O : Finset ι) : Prop :=
  ∀ w, (∃ x, Shows O w x ∧ 0 < g x) ∧ ∃ x, Shows O w x ∧ g x < 0

/-- Every record on `O` admits states with gain at least `m` and at most `-m`. -/
def UnsettledBy (m : ℝ) (g : (∀ i, A i) → ℝ) (O : Finset ι) : Prop :=
  ∀ w, (∃ x, Shows O w x ∧ m ≤ g x) ∧ ∃ x, Shows O w x ∧ g x ≤ -m

/-- Anchor functions assigning two extensions of each full record on `O` with spread at least `Δ`. -/
def HasAnchors (Δ : ℝ) (g : (∀ i, A i) → ℝ) (O : Finset ι)
    (z₁ z₂ : (∀ i, A i) → (∀ i, A i)) : Prop :=
  ∀ w, Shows O w (z₁ w) ∧ Shows O w (z₂ w) ∧ Δ ≤ g (z₁ w) - g (z₂ w)

/-- The two-keys payoff: acting gains `2` if both bits are `true`, and costs `1` otherwise. -/
noncomputable def twoKeys (x : Fin 2 → Bool) : ℝ :=
  if x = fun _ => true then 2 else -1

/-! ## Bridge to ChoicesCausalModels.Causal.WorldModels -/

section Bridge

set_option linter.unusedSectionVars false

private abbrev LibTS (ι : Type u) (A : ι → Type v) [∀ i, Fintype (A i)] :=
  ChoicesCausalModels.Causal.WorldModels.TableSystem ι A

private abbrev LibTask {ι : Type u} [Fintype ι] [DecidableEq ι] (A : ι → Type v)
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (O : Finset ι) :=
  ChoicesCausalModels.Causal.WorldModels.MixedTask A O

private abbrev LibPolicy {ι : Type u} [Fintype ι] [DecidableEq ι] (A : ι → Type v)
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (O : Finset ι) :=
  ChoicesCausalModels.Causal.WorldModels.Policy A O

private def toLibTS {ι : Type u} {A : ι → Type v} [∀ i, Fintype (A i)]
    (M : TableSystem ι A) : LibTS ι A :=
  ⟨M.row, M.row_law, M.acyclic⟩

private def ofLibTS {ι : Type u} {A : ι → Type v} [∀ i, Fintype (A i)]
    (M : LibTS ι A) : TableSystem ι A :=
  ⟨M.row, M.row_law, M.acyclic⟩

private def toLibTask {O : Finset ι} (t : MixedTask A O) : LibTask A O :=
  ⟨t.weight, t.weight_law, t.shown, t.shown_subset⟩

private def ofLibTask {O : Finset ι} (t : LibTask A O) : MixedTask A O :=
  ⟨t.weight, t.weight_law, t.shown, t.shown_subset⟩

private def toLibPolicy {O : Finset ι} (π : Policy A O) : LibPolicy A O :=
  ⟨fun t => π.act (ofLibTask t), fun t => π.act_mem (ofLibTask t), fun t => π.act_shown (ofLibTask t)⟩

private def ofLibPolicy {O : Finset ι} (π : LibPolicy A O) : Policy A O :=
  ⟨fun t => π.act (toLibTask t), fun t => π.act_mem (toLibTask t), fun t => π.act_shown (toLibTask t)⟩

private theorem ofLibTS_toLibTS (M : TableSystem ι A) : ofLibTS (toLibTS M) = M := rfl
private theorem toLibTS_ofLibTS (M : LibTS ι A) : toLibTS (ofLibTS M) = M := rfl

private theorem matters_toLib (M : TableSystem ι A) (H : Set ((∀ i, A i) → ℝ))
    (j : ι) (x : ∀ i, A i) :
    (toLibTS M).Matters H j x ↔ M.Matters H j x := Iff.rfl

private theorem effectsFirst_toLib (M : TableSystem ι A) (order : Fin (Fintype.card ι) ≃ ι) :
    (toLibTS M).EffectsFirst order ↔ M.EffectsFirst order := Iff.rfl

private theorem close_toLib (η : ℝ) (H : Set ((∀ i, A i) → ℝ)) (M N : TableSystem ι A) :
    ChoicesCausalModels.Causal.WorldModels.Close η H (toLibTS M) (toLibTS N) ↔ Close η H M N :=
  Iff.rfl

private theorem silentEdit_toLib (H : Set ((∀ i, A i) → ℝ)) (j : ι) (M N : TableSystem ι A) :
    ChoicesCausalModels.Causal.WorldModels.SilentEdit H j (toLibTS M) (toLibTS N) ↔
      SilentEdit H j M N := Iff.rfl

private theorem editWithin_toLib (ε : ℝ) (H : Set ((∀ i, A i) → ℝ)) (j : ι) (M N : TableSystem ι A) :
    ChoicesCausalModels.Causal.WorldModels.EditWithin ε H j (toLibTS M) (toLibTS N) ↔
      EditWithin ε H j M N := Iff.rfl

private theorem reachedBy_silentEdit_toLib (H : Set ((∀ i, A i) → ℝ))
    (order : Fin (Fintype.card ι) ≃ ι) (M N : TableSystem ι A) :
    ChoicesCausalModels.Causal.WorldModels.ReachedBy
      (ChoicesCausalModels.Causal.WorldModels.SilentEdit H) order (toLibTS M) (toLibTS N) ↔
    ReachedBy (SilentEdit H) order M N := by
  constructor
  · rintro ⟨K, h0, hlast, hstep⟩
    exact ⟨fun t => ofLibTS (K t), by simp [h0, ofLibTS_toLibTS], by simp [hlast, ofLibTS_toLibTS],
      fun t => (silentEdit_toLib H _ _ _).1 (by simpa [toLibTS_ofLibTS] using hstep t)⟩
  · rintro ⟨K, h0, hlast, hstep⟩
    exact ⟨fun t => toLibTS (K t), by simp [h0], by simp [hlast],
      fun t => (silentEdit_toLib H _ _ _).2 (hstep t)⟩

private theorem reachedBy_editWithin_toLib (ε : ℝ) (H : Set ((∀ i, A i) → ℝ))
    (order : Fin (Fintype.card ι) ≃ ι) (M N : TableSystem ι A) :
    ChoicesCausalModels.Causal.WorldModels.ReachedBy
      (ChoicesCausalModels.Causal.WorldModels.EditWithin ε H) order (toLibTS M) (toLibTS N) ↔
    ReachedBy (EditWithin ε H) order M N := by
  constructor
  · rintro ⟨K, h0, hlast, hstep⟩
    exact ⟨fun t => ofLibTS (K t), by simp [h0, ofLibTS_toLibTS], by simp [hlast, ofLibTS_toLibTS],
      fun t => (editWithin_toLib ε H _ _ _).1 (by simpa [toLibTS_ofLibTS] using hstep t)⟩
  · rintro ⟨K, h0, hlast, hstep⟩
    exact ⟨fun t => toLibTS (K t), by simp [h0], by simp [hlast],
      fun t => (editWithin_toLib ε H _ _ _).2 (hstep t)⟩

private theorem tableRecovery_toLib (ε : ℝ) (H : Set ((∀ i, A i) → ℝ)) (M N : TableSystem ι A) :
    ChoicesCausalModels.Causal.WorldModels.TableRecovery ε H (toLibTS M) (toLibTS N) ↔
      TableRecovery ε H M N :=
  ⟨fun ⟨h1, h2, h3⟩ =>
      ⟨fun order ho => (reachedBy_editWithin_toLib ε H order M N).1 (h1 order ho), h2, h3⟩,
   fun ⟨h1, h2, h3⟩ =>
      ⟨fun order ho => (reachedBy_editWithin_toLib ε H order M N).2 (h1 order ho), h2, h3⟩⟩

private theorem regretAtMost_toLib (M : TableSystem ι A) (g : (∀ i, A i) → ℝ) {O : Finset ι}
    (π : Policy A O) (δ : ℝ) :
    (toLibTS M).RegretAtMost g (toLibPolicy π) δ ↔ M.RegretAtMost g π δ := by
  constructor
  · intro h t π'
    exact h (toLibTask t) (toLibPolicy π')
  · intro h t π'
    exact h (ofLibTask t) (ofLibPolicy π')

end Bridge

/-! ## Principal theorem and example proofs -/

/-- Two-key three-graph collision (Example 1). -/
theorem two_keys_collision :
    ∃ A B C : TableSystem (Fin 2) (fun _ => Bool),
      (∀ x, A.row 0 x true = 1 / 2 ∧ A.row 1 x true = if x 0 then 1 / 2 else 9 / 10) ∧
      (∀ i x, B.row i x true = 1 / 2) ∧
      (∀ x, C.row 1 x true = 1 / 2 ∧ C.row 0 x true = if x 1 then 1 / 2 else 1 / 10) ∧
      (∀ i k, A.Arrow i k ↔ i = 0 ∧ k = 1) ∧
      (∀ i k, ¬ B.Arrow i k) ∧
      (∀ i k, C.Arrow i k ↔ i = 1 ∧ k = 0) ∧
      ∀ M N, (M = A ∨ M = B ∨ M = C) → (N = A ∨ N = B ∨ N = C) →
        Close 0 (readouts twoKeys ∅) M N ∧
        ∀ (π : Policy (fun _ : Fin 2 => Bool) ∅) (δ : ℝ),
          M.RegretAtMost twoKeys π δ ↔ N.RegretAtMost twoKeys π δ := by
  refine ⟨ofLibTS ChoicesCausalModels.Causal.WorldModels.Examples.xCausesY,
    ofLibTS ChoicesCausalModels.Causal.WorldModels.Examples.independent,
    ofLibTS ChoicesCausalModels.Causal.WorldModels.Examples.yCausesX,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp [ofLibTS, ChoicesCausalModels.Causal.WorldModels.Examples.xCausesY,
      ChoicesCausalModels.Causal.WorldModels.Examples.causeEffect_row,
      ChoicesCausalModels.Foundations.Probability.bernoulliVec]
  · intro i x
    simp [ofLibTS, ChoicesCausalModels.Causal.WorldModels.Examples.independent,
      ChoicesCausalModels.Causal.WorldModels.Examples.causeEffect_row,
      ChoicesCausalModels.Foundations.Probability.bernoulliVec]
  · intro x
    simp [ofLibTS, ChoicesCausalModels.Causal.WorldModels.Examples.yCausesX,
      ChoicesCausalModels.Causal.WorldModels.Examples.causeEffect_row,
      ChoicesCausalModels.Foundations.Probability.bernoulliVec]
  · exact ChoicesCausalModels.Causal.WorldModels.Examples.arrows.1
  · exact ChoicesCausalModels.Causal.WorldModels.Examples.arrows.2.1
  · exact ChoicesCausalModels.Causal.WorldModels.Examples.arrows.2.2
  · intro M N hM hN
    have hM' : toLibTS M = ChoicesCausalModels.Causal.WorldModels.Examples.xCausesY ∨
        toLibTS M = ChoicesCausalModels.Causal.WorldModels.Examples.independent ∨
        toLibTS M = ChoicesCausalModels.Causal.WorldModels.Examples.yCausesX := by
      rcases hM with rfl | rfl | rfl <;> simp [toLibTS_ofLibTS]
    have hN' : toLibTS N = ChoicesCausalModels.Causal.WorldModels.Examples.xCausesY ∨
        toLibTS N = ChoicesCausalModels.Causal.WorldModels.Examples.independent ∨
        toLibTS N = ChoicesCausalModels.Causal.WorldModels.Examples.yCausesX := by
      rcases hN with rfl | rfl | rfl <;> simp [toLibTS_ofLibTS]
    refine ⟨(close_toLib 0 (readouts twoKeys ∅) M N).1
      (ChoicesCausalModels.Causal.WorldModels.Examples.twoKeys_close hM' hN'), fun π δ => ?_⟩
    rw [← regretAtMost_toLib M twoKeys π δ, ← regretAtMost_toLib N twoKeys π δ]
    exact ChoicesCausalModels.Causal.WorldModels.Examples.twoKeys_regretAtMost hM' hN'
      (toLibPolicy π) δ

/-- Unique identifiability (Theorem 2). -/
theorem behaviour_determines_model :
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {A : ι → Type v} [∀ i, Fintype (A i)]
      [∀ i, DecidableEq (A i)] [∀ i, Nontrivial (A i)] (H : Set ((∀ i, A i) → ℝ))
      (M : TableSystem ι A), (∀ N, Close 0 H M N → N = M) ↔ ∀ j x, M.Matters H j x := by
  intro ι _ _ A _ _ _ H M
  have h := ChoicesCausalModels.Causal.WorldModels.behaviourDeterminesModel H (toLibTS M)
  constructor
  · intro huniq j x
    exact (matters_toLib M H j x).1 (h.1 (fun N hN => by
      have eq := huniq (ofLibTS N) ((close_toLib 0 H M (ofLibTS N)).1 (by simpa [toLibTS_ofLibTS] using hN))
      exact (toLibTS_ofLibTS N).symm.trans (congrArg toLibTS eq)) j x)
  · intro hmat N hN
    have eq := h.2 (fun j x => (matters_toLib M H j x).2 (hmat j x)) (toLibTS N) ((close_toLib 0 H M N).2 hN)
    exact (ofLibTS_toLibTS N).symm.trans (congrArg ofLibTS eq)

/-- Equivalence by single-table changes (Theorem 2). -/
theorem same_behaviour_by_silent_edits :
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {A : ι → Type v} [∀ i, Fintype (A i)]
      [∀ i, DecidableEq (A i)] (H : Set ((∀ i, A i) → ℝ)) (M N : TableSystem ι A),
      (Close 0 H M N ↔ ∃ order, ReachedBy (SilentEdit H) order M N) ∧
        (∃ order, M.EffectsFirst order) ∧
          ∀ order, M.EffectsFirst order → Close 0 H M N → ReachedBy (SilentEdit H) order M N := by
  intro ι _ _ A _ _ H M N
  obtain ⟨hiff, hex, hall⟩ :=
    ChoicesCausalModels.Causal.WorldModels.sameBehaviourBySilentEdits H (toLibTS M) (toLibTS N)
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hc
      obtain ⟨order, hr⟩ := hiff.1 ((close_toLib 0 H M N).2 hc)
      exact ⟨order, (reachedBy_silentEdit_toLib H order M N).1 hr⟩
    · rintro ⟨order, hr⟩
      exact (close_toLib 0 H M N).1 (hiff.2 ⟨order, (reachedBy_silentEdit_toLib H order M N).2 hr⟩)
  · obtain ⟨order, ho⟩ := hex
    exact ⟨order, (effectsFirst_toLib M order).1 ho⟩
  · intro order ho hc
    exact (reachedBy_silentEdit_toLib H order M N).1
      (hall order ((effectsFirst_toLib M order).2 ho) ((close_toLib 0 H M N).2 hc))

/-- A reversal admits a third graph (Corollary 3). -/
theorem never_only_the_direction :
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {A : ι → Type v} [∀ i, Fintype (A i)]
      [∀ i, DecidableEq (A i)] (H : Set ((∀ i, A i) → ℝ)) (M N : TableSystem ι A) (i k : ι),
      Close 0 H M N → M.Reaches i k → N.Reaches k i → i ≠ k →
        ∃ K : TableSystem ι A, Close 0 H M K ∧ ¬ K.Reaches i k ∧ ¬ K.Reaches k i := by
  intro ι _ _ A _ _ H M N i k hc hM hN hne
  obtain ⟨K, hK, h1, h2⟩ :=
    ChoicesCausalModels.Causal.WorldModels.neverOnlyTheDirection H (toLibTS M) (toLibTS N) i k
      hc hM hN hne
  exact ⟨ofLibTS K, hK, h1, h2⟩

/-- One state for the whole path (Theorem 6). -/
theorem path_test :
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {A : ι → Type v} [∀ i, Fintype (A i)]
      [∀ i, DecidableEq (A i)] (H : Set ((∀ i, A i) → ℝ)) (M : TableSystem ι A) (j : ι)
      (x : ∀ i, A i), M.Matters H j x ↔ ∃ y, M.SameSituation j x y ∧
        ∃ k, Relation.ReflTransGen (M.ActsAt y) j k ∧ ∃ h ∈ H, ∃ a, h (Function.update y k a) ≠ h y := by
  intro ι _ _ A _ _ H M j x
  exact ChoicesCausalModels.Causal.WorldModels.pathTest H (toLibTS M) j x

/-- Local signal test (Theorem 7(a)). -/
theorem local_signal_test :
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {A : ι → Type v} [∀ i, Fintype (A i)]
      [∀ i, DecidableEq (A i)] [∀ i, Nontrivial (A i)] (H : Set ((∀ i, A i) → ℝ))
      (M : TableSystem ι A), (∀ N, Close 0 H M N → N = M) ↔
        ∀ j x, ∃ y, M.SameSituation j x y ∧ (SensitiveTo H j y ∨ ∃ k, M.ActsAt y j k) := by
  intro ι _ _ A _ _ _ H M
  have h := ChoicesCausalModels.Causal.WorldModels.localSignalTest H (toLibTS M)
  constructor
  · intro huniq
    exact h.1 fun N hN => by
      have eq := huniq (ofLibTS N) hN
      exact (toLibTS_ofLibTS N).symm.trans (congrArg toLibTS eq)
  · intro hsig N hN
    have eq := h.2 hsig (toLibTS N) hN
    exact (ofLibTS_toLibTS N).symm.trans (congrArg ofLibTS eq)

/-- Minimum measurements (Theorem 7(b)–(c)). -/
theorem minimum_measurements :
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {A : ι → Type v} [∀ i, Fintype (A i)]
      [∀ i, DecidableEq (A i)] [∀ i, Nontrivial (A i)] (H : Set ((∀ i, A i) → ℝ)) (S : Set ι),
      (∀ M : TableSystem ι A, (∀ N, Close 0 (measuredReadouts H S) M N → N = M) ↔
        M.neededMarginals H ⊆ S) ∧
      ((∀ M N : TableSystem ι A, Close 0 (measuredReadouts H S) M N → N = M) ↔
        flatCoordinates H ⊆ S) := by
  intro ι _ _ A _ _ _ H S
  obtain ⟨hpoint, hunif⟩ := ChoicesCausalModels.Causal.WorldModels.minimumMeasurements H S
  refine ⟨fun M => ?_, ?_⟩
  · have h := hpoint (toLibTS M)
    constructor
    · intro huniq
      exact h.1 fun N hN => by
        have eq := huniq (ofLibTS N) hN
        exact (toLibTS_ofLibTS N).symm.trans (congrArg toLibTS eq)
    · intro hsub N hN
      have eq := h.2 hsub (toLibTS N) hN
      exact (ofLibTS_toLibTS N).symm.trans (congrArg ofLibTS eq)
  · constructor
    · intro hall
      exact hunif.1 fun M N hMN => by
        have eq := hall (ofLibTS M) (ofLibTS N) hMN
        exact (toLibTS_ofLibTS N).symm.trans ((congrArg toLibTS eq).trans (toLibTS_ofLibTS M))
    · intro hsub M N hMN
      have eq := hunif.2 hsub (toLibTS M) (toLibTS N) hMN
      exact (ofLibTS_toLibTS N).symm.trans ((congrArg ofLibTS eq).trans (ofLibTS_toLibTS M))

/-- Stability along effects-first edits (Theorem 8(a)). -/
theorem errors_do_not_pile_up :
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {A : ι → Type v} [∀ i, Fintype (A i)]
      [∀ i, DecidableEq (A i)] (H : Set ((∀ i, A i) → ℝ)) (M N : TableSystem ι A) (η : ℝ),
      Close η H M N → ∀ order, M.EffectsFirst order →
        ReachedBy (EditWithin (2 * η) H) order M N := by
  intro ι _ _ A _ _ H M N η hc order ho
  exact (reachedBy_editWithin_toLib (2 * η) H order M N).1
    (ChoicesCausalModels.Causal.WorldModels.errorsDoNotPileUp H (toLibTS M) (toLibTS N) η
      ((close_toLib η H M N).2 hc) order ((effectsFirst_toLib M order).2 ho))

/-- Direct bounds and preservation of arrows (Theorem 8(b)–(c)). -/
theorem strong_arrows_survive :
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {A : ι → Type v} [∀ i, Fintype (A i)]
      [∀ i, DecidableEq (A i)] (H : Set ((∀ i, A i) → ℝ)) (M N : TableSystem ι A) (η : ℝ),
      Close η H M N →
        (∀ j, (∀ i, M.Reaches j i → ¬ N.Arrow i j) → RowsWithin (2 * η) H j M N) ∧
          (M.ArrowsStrongerThan (2 * η) H →
            (∀ i k, M.Arrow i k → N.Arrow i k) ∧ ∀ j, RowsWithin (2 * η) H j M N) := by
  intro ι _ _ A _ _ H M N η hc
  exact ChoicesCausalModels.Causal.WorldModels.strongArrowsSurvive H (toLibTS M) (toLibTS N) η
    ((close_toLib η H M N).2 hc)

/-- Sharp factor (Proposition 9). -/
theorem factor_two_is_needed :
    ∀ r : ℝ, r < 2 → ∃ (H : Set ((Fin 2 → Bool) → ℝ)) (M N : TableSystem (Fin 2) fun _ => Bool)
      (η : ℝ), 0 < η ∧ Close η H M N ∧ ∀ order, ¬ ReachedBy (EditWithin (r * η) H) order M N := by
  intro r hr
  obtain ⟨H, M, N, η, hη, hc, hno⟩ :=
    ChoicesCausalModels.Causal.WorldModels.Examples.factorTwoIsNeeded r hr
  refine ⟨H, ofLibTS M, ofLibTS N, η, hη, ?_, fun order hreach => ?_⟩
  · exact (close_toLib η H (ofLibTS M) (ofLibTS N)).1 (by simpa [toLibTS_ofLibTS] using hc)
  · exact hno order (by simpa [toLibTS_ofLibTS] using (reachedBy_editWithin_toLib (r * η) H order (ofLibTS M) (ofLibTS N)).2 hreach)

/-- Optimal choices recover readout means (Theorem 10). -/
theorem optimal_choices_show_means :
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {A : ι → Type v} [∀ i, Fintype (A i)]
      [∀ i, DecidableEq (A i)] (g : (∀ i, A i) → ℝ) (O : Finset ι) (M N : TableSystem ι A),
      Unsettled g O →
        ((∃ π : Policy A O, M.RegretAtMost g π 0 ∧ N.RegretAtMost g π 0) ↔
          Close 0 (readouts g O) M N) := by
  intro ι _ _ A _ _ g O M N hu
  have h := ChoicesCausalModels.Causal.WorldModels.optimalChoicesShowMeans g O (toLibTS M) (toLibTS N) hu
  constructor
  · rintro ⟨π, hM, hN⟩
    exact (close_toLib 0 (readouts g O) M N).1
      (h.1 ⟨toLibPolicy π, (regretAtMost_toLib M g π 0).2 hM, (regretAtMost_toLib N g π 0).2 hN⟩)
  · intro hc
    obtain ⟨π, hM, hN⟩ := h.2 ((close_toLib 0 (readouts g O) M N).2 hc)
    exact ⟨ofLibPolicy π, (regretAtMost_toLib M g (ofLibPolicy π) 0).1 hM,
      (regretAtMost_toLib N g (ofLibPolicy π) 0).1 hN⟩

/-- Low-regret choices recover approximate means (Theorem 10). -/
theorem good_choices_show_means :
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {A : ι → Type v} [∀ i, Fintype (A i)]
      [∀ i, DecidableEq (A i)] (g : (∀ i, A i) → ℝ) (O : Finset ι) (M N : TableSystem ι A)
      (m δ : ℝ), 0 < m → (∀ x, |g x| ≤ 1) → UnsettledBy m g O →
        (∃ π : Policy A O, M.RegretAtMost g π δ ∧ N.RegretAtMost g π δ) →
          Close (4 * (1 + 1 / m) * δ) (readouts g O) M N := by
  intro ι _ _ A _ _ g O M N m δ hm hbd hu ⟨π, hM, hN⟩
  exact ChoicesCausalModels.Causal.WorldModels.goodChoicesShowMeans g O (toLibTS M) (toLibTS N) m δ
    hm hbd hu ⟨toLibPolicy π, (regretAtMost_toLib M g π δ).2 hM, (regretAtMost_toLib N g π δ).2 hN⟩

/-- Agent identifiability and stability (Theorem 10, combining Theorems 2 and 8). -/
theorem agents_reveal_their_model :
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
            (∀ i k, M.Arrow i k → N.Arrow i k) ∧ ∀ j, RowsWithin ε (readouts g O) j M N) := by
  intro ι _ _ A _ _ _ g O M π
  obtain ⟨hopt, happrox⟩ :=
    ChoicesCausalModels.Causal.WorldModels.agentsRevealTheirModel g O (toLibTS M) (toLibPolicy π)
  refine ⟨fun hu hreg => ?_, fun m δ ε hm hε hbd hu hregM N hregN => ?_⟩
  · have hiff := hopt hu ((regretAtMost_toLib M g π 0).2 hreg)
    constructor
    · intro huniq j x
      exact hiff.1 (fun N hN => by
        have eq := huniq (ofLibTS N) ((regretAtMost_toLib (ofLibTS N) g π 0).1 (by simpa [toLibTS_ofLibTS] using hN))
        exact (toLibTS_ofLibTS N).symm.trans (congrArg toLibTS eq)) j x
    · intro hmat N hN
      have eq := hiff.2 hmat (toLibTS N) ((regretAtMost_toLib N g π 0).2 hN)
      exact (ofLibTS_toLibTS N).symm.trans (congrArg ofLibTS eq)
  · obtain ⟨hchain, hdirect, hstrong⟩ := happrox m δ ε hm hε hbd hu
      ((regretAtMost_toLib M g π δ).2 hregM) (toLibTS N) ((regretAtMost_toLib N g π δ).2 hregN)
    exact ⟨fun order ho => (reachedBy_editWithin_toLib ε (readouts g O) order M N).1 (hchain order ho),
      hdirect, hstrong⟩

/-- Calibration by a common optimal policy (Theorem 12, exact). -/
theorem unknown_payoff_exact :
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {A : ι → Type v} [∀ i, Fintype (A i)]
      [∀ i, DecidableEq (A i)] (g g' : (∀ i, A i) → ℝ) (O : Finset ι) (M N : TableSystem ι A),
      (((∀ x, 0 ≤ g x) ∨ (∀ x, g x ≤ 0)) →
        ∃ p : ℝ, ∃ hp : p ∈ Set.Icc (0 : ℝ) 1, ∀ K : TableSystem ι A,
          K.RegretAtMost g (constPolicy O p hp) 0) ∧
      (Unsettled g O → Unsettled g' O →
        ((∃ π : Policy A O, M.RegretAtMost g π 0 ∧ N.RegretAtMost g' π 0) ↔
          ∃ c : ℝ, 0 < c ∧ g' = (fun x => c * g x) ∧ Close 0 (readouts g O) M N)) := by
  intro ι _ _ A _ _ g g' O M N
  obtain ⟨hconst, hiff⟩ :=
    ChoicesCausalModels.Causal.WorldModels.unknownPayoffExact g g' O (toLibTS M) (toLibTS N)
  refine ⟨fun hsign => ?_, fun hu hu' => ?_⟩
  · obtain ⟨p, hp, hall⟩ := hconst hsign
    exact ⟨p, hp, fun K => (regretAtMost_toLib K g (constPolicy O p hp) 0).1 (hall (toLibTS K))⟩
  · have h := hiff hu hu'
    constructor
    · rintro ⟨π, hM, hN⟩
      exact h.1 ⟨toLibPolicy π, (regretAtMost_toLib M g π 0).2 hM,
        (regretAtMost_toLib N g' π 0).2 hN⟩
    · intro hc
      obtain ⟨π, hM, hN⟩ := h.2 hc
      exact ⟨ofLibPolicy π, (regretAtMost_toLib M g (ofLibPolicy π) 0).1 hM,
        (regretAtMost_toLib N g' (ofLibPolicy π) 0).1 hN⟩

/-- Calibration by a common low-regret policy (Theorem 12, approximate). -/
theorem unknown_payoff_approximate :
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
            TableRecovery (8 * (1 + 1 / m) * δ') (readouts g O) M N := by
  intro ι _ _ A _ _ g g' O M N π m δ hm hm1 hδ hg hg' hu hu' hM hN
  obtain ⟨c, hc, hdiff, hM', hN', hclose, hrec⟩ :=
    ChoicesCausalModels.Causal.WorldModels.unknownPayoffApproximate g g' O (toLibTS M) (toLibTS N)
      (toLibPolicy π) m δ hm hm1 hδ hg hg' hu hu'
      ((regretAtMost_toLib M g π δ).2 hM) ((regretAtMost_toLib N g' π δ).2 hN)
  exact ⟨c, hc, hdiff, (regretAtMost_toLib M g π _).1 hM', (regretAtMost_toLib N g π _).1 hN',
    hclose, (tableRecovery_toLib _ _ M N).1 hrec⟩

/-- Logit comparison without observations (Proposition 13). -/
theorem softmax_no_obs :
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
                  TableRecovery (2 * (γ / β)) (readouts g ∅) M N)) := by
  intro ι _ _ A _ _ g g' M N β β' hβ hβ'
  obtain ⟨hiff, hbeta, hquant⟩ :=
    ChoicesCausalModels.Causal.WorldModels.softmaxNoObs g g' (toLibTS M) (toLibTS N) β β' hβ hβ'
  refine ⟨hiff, hbeta, fun βmax ε hβm hβ'm hg hg' hdiff => ?_⟩
  obtain ⟨hgdiff, hclose, hrec, hsame⟩ := hquant βmax ε hβm hβ'm hg hg' hdiff
  refine ⟨hgdiff, hclose, (tableRecovery_toLib _ _ M N).1 hrec, fun hgg hbb => ?_⟩
  obtain ⟨hclose', hrec'⟩ := hsame hgg hbb
  exact ⟨hclose', (tableRecovery_toLib _ _ M N).1 hrec'⟩

/-- Pure-profile logit failure with observations (Example 14). -/
theorem softmax_pure_fails_with_obs :
    let O : Finset (Fin 2) := {0}
    let g : (Fin 2 → Bool) → ℝ := fun x => if x 1 then 1 else -1
    ∃ M N : TableSystem (Fin 2) (fun _ => Bool),
      M.row 0 ≠ N.row 0 ∧
        (∀ (β : ℝ) (S : Finset (Fin 2)) (hS : S ⊆ O) (s : ∀ _ : Fin 2, Bool → Bool)
          (w : Fin 2 → Bool),
          (0 < M.recordProb (pureTask s hS) w ↔ 0 < N.recordProb (pureTask s hS) w) ∧
            M.boltzmannAct g β (pureTask s hS) w = N.boltzmannAct g β (pureTask s hS) w) ∧
        ¬ Close 0 (readouts g O) M N := by
  obtain ⟨M, N, hrow, hpure, hnot⟩ :=
    ChoicesCausalModels.Causal.WorldModels.softmaxPureFailsWithObs
  exact ⟨ofLibTS M, ofLibTS N, hrow, hpure, hnot⟩

/-- Two-anchor logit comparison with observations (Theorem 15). -/
theorem softmax_two_anchors :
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
                TableRecovery (2 * η) (readoutsPlus g O) M N)) := by
  intro ι _ _ A _ _ g g' O M N β β' Δ z₁ z₂ hβ hβ' hΔ hanc
  obtain ⟨hiff, himp, hquant⟩ :=
    ChoicesCausalModels.Causal.WorldModels.softmaxTwoAnchors g g' O (toLibTS M) (toLibTS N)
      β β' Δ z₁ z₂ hβ hβ' hΔ hanc
  refine ⟨hiff, fun h => ?_, fun βmax ε hβm hβ'm hg hg' => ?_⟩
  · obtain ⟨hcl, hall⟩ := himp h
    exact ⟨hcl, fun t w => hall (toLibTask t) w⟩
  · obtain ⟨hgen, hsame⟩ := hquant βmax ε hβm hβ'm hg hg'
    refine ⟨fun h => ?_, fun hgg hbb h => ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hgen h
      exact ⟨h1, h2, h3, (tableRecovery_toLib _ _ M N).1 h4⟩
    · obtain ⟨h1, h2, h3⟩ := hsame hgg hbb h
      exact ⟨h1, h2, (tableRecovery_toLib _ _ M N).1 h3⟩

/-- Identifying records (Corollary 16). -/
theorem identifying_records :
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {A : ι → Type v} [∀ i, Fintype (A i)]
      [∀ i, DecidableEq (A i)] [∀ i, Nontrivial (A i)] (g : (∀ i, A i) → ℝ) (O : Finset ι)
      (M : TableSystem ι A), (∀ N, Close 0 (readoutsPlus g O) M N → N = M) ↔
        M.neededMarginals {g} ⊆ (O : Set ι) := by
  intro ι _ _ A _ _ _ g O M
  have h := ChoicesCausalModels.Causal.WorldModels.identifyingRecords g O (toLibTS M)
  constructor
  · intro huniq
    exact h.1 fun N hN => by
      have eq := huniq (ofLibTS N) hN
      exact (toLibTS_ofLibTS N).symm.trans (congrArg toLibTS eq)
  · intro hsub N hN
    have eq := h.2 hsub (toLibTS N) hN
    exact (ofLibTS_toLibTS N).symm.trans (congrArg ofLibTS eq)

end ChoicesCausalModels.Main
