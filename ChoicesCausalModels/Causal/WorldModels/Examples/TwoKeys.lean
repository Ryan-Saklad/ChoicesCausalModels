module

public import ChoicesCausalModels.Causal.WorldModels.Choices
public import ChoicesCausalModels.Causal.WorldModels.PathTest
public import ChoicesCausalModels.Foundations.Probability.Bernoulli

@[expose] public section

/-! # Two keys, and why errors need the factor 2

Models of two yes/no variables, `x` (the index 0) and `y` (the index 1).

*Two keys.* An agent that sees nothing decides whether to act. Three models of the world:

* `xCausesY`: `P(x = 1) = 1/2`, `P(y = 1 | x = 1) = 1/2` and `P(y = 1 | x = 0) = 9/10`;
* `independent`: `x` and `y` are independent, and each is 1 with the probability `1/2`;
* `yCausesX`: `P(y = 1) = 1/2`, `P(x = 1 | y = 1) = 1/2` and `P(x = 1 | y = 0) = 1/10`.

With the payoff `twoKeys` (acting gains 2 if `x = y = 1` and costs 1 otherwise) no task tells the
three models apart, although their graphs differ (`arrows`, `twoKeys_close`,
`twoKeys_regretAtMost`). The reason is that `y` makes no difference when `x = 0`, so
`P(y = 1 | x = 0)` stays hidden, and with it the arrow. The same holds with `x` and `y` exchanged.

With the payoff `revealing` (acting gains 2 if `x = y = 1` and costs 1, 3, 2 in the states
`(0, 0)`, `(0, 1)`, `(1, 0)`) both variables make a difference in every state. Then an optimal agent
reveals its model, whatever it is (`revealing_unique`). For example, set one variable to 0 and leave
the other one alone, and mix this with the sure gain. The agent begins to act at a share of the sure
gain that differs between the models (`switchPoints`).

*The factor 2.* `factorTwoIsNeeded`: two models `x → y` whose behaviour agrees up to `η`, while the
law of `x` differs by nearly `2 η` and `x` has at least the influence 1.
-/

namespace ChoicesCausalModels.Causal.WorldModels.Examples

open ChoicesCausalModels.Foundations.Decision
open ChoicesCausalModels.Foundations.Probability
open TableSystem

/-! ### A cause and an effect -/

/-- Two yes/no variables, a cause `c` and an effect. The cause is 1 with the probability `r`. The
effect is 1 with the probability `p` if the cause is 1, and with the probability `q` if the cause
is 0. -/
noncomputable def causeEffect (c : Fin 2) {r p q : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    TableSystem (Fin 2) fun _ => Bool where
  row i x := bernoulliVec (if i = c then r else if x c then p else q)
  row_law i x := by
    split_ifs
    exacts [isProbVec_bernoulliVec hr.1 hr.2, isProbVec_bernoulliVec hp.1 hp.2,
      isProbVec_bernoulliVec hq.1 hq.2]
  acyclic := by
    refine ⟨fun i => if i = c then ∅ else {c}, ⟨fun i => if i = c then 0 else 1, fun i j hj => ?_⟩,
      fun i x y hxy => ?_⟩
    · by_cases hi : i = c <;> simp_all
    · by_cases hi : i = c
      · simp [hi]
      · have : x c = y c := hxy c (by simp [hi])
        simp [hi, this]

section CauseEffect

variable {c : Fin 2} {r p q : ℝ} {hr : r ∈ Set.Icc (0 : ℝ) 1} {hp : p ∈ Set.Icc (0 : ℝ) 1}
  {hq : q ∈ Set.Icc (0 : ℝ) 1}

theorem causeEffect_row (i : Fin 2) (x : Fin 2 → Bool) :
    (causeEffect c hr hp hq).row i x = bernoulliVec (if i = c then r else if x c then p else q) :=
  rfl

/-- The only possible arrow leads from the cause to the effect. It is there if the two laws of the
effect differ. -/
theorem causeEffect_arrow {i k : Fin 2} :
    (causeEffect c hr hp hq).Arrow i k ↔ i = c ∧ k ≠ c ∧ p ≠ q := by
  constructor
  · rintro ⟨x, a, hne⟩
    rw [causeEffect_row, causeEffect_row] at hne
    refine ⟨?_, ?_, ?_⟩
    · by_contra hi
      exact hne (by rw [Function.update_of_ne (Ne.symm hi)])
    · rintro rfl
      simp at hne
    · rintro rfl
      simp at hne
  · rintro ⟨rfl, hk, hpq⟩
    refine ⟨fun _ => true, false, fun eq => hpq ?_⟩
    have := congrFun eq true
    simpa [causeEffect_row, hk, bernoulliVec, eq_comm] using this

end CauseEffect

private theorem sum_states (F : (Fin 2 → Bool) → ℝ) : ∑ x, F x =
    F ![true, true] + F ![true, false] + (F ![false, true] + F ![false, false]) := by
  rw [← (finTwoArrowEquiv Bool).symm.sum_comp, Fintype.sum_prod_type]
  simp

/-! ### Two keys -/

/-- The number `1/2` is a probability. -/
theorem half_mem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num

/-- The model `x → y`: if `x = 0`, then `y = 1` has the probability `9/10`. -/
noncomputable def xCausesY : TableSystem (Fin 2) fun _ => Bool :=
  causeEffect 0 half_mem half_mem (q := 9 / 10) (by norm_num)

/-- The model without arrows: two fair coins. -/
noncomputable def independent : TableSystem (Fin 2) fun _ => Bool :=
  causeEffect 0 half_mem half_mem half_mem

/-- The model `y → x`: if `y = 0`, then `x = 1` has the probability `1/10`. -/
noncomputable def yCausesX : TableSystem (Fin 2) fun _ => Bool :=
  causeEffect 1 half_mem half_mem (q := 1 / 10) (by norm_num)

/-- The three models have three different graphs. -/
theorem arrows : (∀ i k, xCausesY.Arrow i k ↔ i = 0 ∧ k = 1) ∧
    (∀ i k, ¬ independent.Arrow i k) ∧ ∀ i k, yCausesX.Arrow i k ↔ i = 1 ∧ k = 0 := by
  refine ⟨fun i k => ?_, fun i k => ?_, fun i k => ?_⟩
  · rw [xCausesY, causeEffect_arrow]
    have : k ≠ 0 ↔ k = 1 := by omega
    norm_num [this]
  · rw [independent, causeEffect_arrow]
    simp
  · rw [yCausesX, causeEffect_arrow]
    have : k ≠ 1 ↔ k = 0 := by omega
    norm_num [this]

/-- The payoff "two keys": acting gains 2 if `x = y = 1`, and it costs 1 otherwise. -/
noncomputable def twoKeys (x : Fin 2 → Bool) : ℝ :=
  if x = fun _ => true then 2 else -1

/-- The mean gain depends only on the probability that both variables are 1. -/
theorem meanThrough_twoKeys (M : TableSystem (Fin 2) fun _ => Bool) (s : Fin 2 → Bool → Bool) :
    M.meanThrough twoKeys s = 3 * M.lawThrough s (fun _ => true) - 1 := by
  have split (x : Fin 2 → Bool) :
      twoKeys x = 3 * (if x = fun _ => true then 1 else 0) - 1 := by
    rw [twoKeys]
    split_ifs <;> norm_num
  have : M.meanThrough twoKeys s =
      expectation (M.lawThrough s) fun x => 3 * (if x = fun _ => true then 1 else 0) - 1 := by
    simp only [meanThrough, funext split]
  rw [this, expectation_sub, expectation_const_mul,
    expectation_const_of_sum (M.isProbVec_lawThrough s).sum_eq_one]
  simp [expectation]

/-- In all three models each variable is a fair coin when the other one is 1. -/
theorem row_of_ones {M : TableSystem (Fin 2) fun _ => Bool}
    (hM : M = xCausesY ∨ M = independent ∨ M = yCausesX) (i : Fin 2) :
    M.row i (fun _ => true) = bernoulliVec (1 / 2) := by
  rcases hM with rfl | rfl | rfl <;> simp [xCausesY, independent, yCausesX, causeEffect_row]

/-- **The numbers.** In each of the three models the probability that both variables are 1 is `1/4`
if nothing is set, `1/2` if one variable is set to 1 and the other one is left alone, and 0 if a
variable is set to 0. -/
theorem twoKeys_numbers {M : TableSystem (Fin 2) fun _ => Bool}
    (hM : M = xCausesY ∨ M = independent ∨ M = yCausesX) :
    M.lawThrough (fun _ => id) (fun _ => true) = 1 / 4 ∧
      (∀ i, M.lawThrough (Function.update (fun _ => id) i fun _ => true) (fun _ => true) =
        1 / 2) ∧
      ∀ i s, M.lawThrough (Function.update s i fun _ => false) (fun _ => true) = 0 := by
  have one : pushMass id (bernoulliVec (1 / 2)) true = 1 / 2 := by
    rw [pushMass_id, bernoulliVec_apply_true]
  have set (b : Bool) : pushMass (fun _ => b) (bernoulliVec (1 / 2)) true = if b then 1 else 0 := by
    cases b <;> simp [pushMass, bernoulliVec]
  refine ⟨?_, fun i => ?_, fun i s => ?_⟩
  · simp only [lawThrough, row_of_ones hM, one, Fin.prod_univ_two]
    norm_num
  · simp only [lawThrough, row_of_ones hM, Fin.prod_univ_two]
    generalize bernoulliVec (1 / 2) = coin at one set
    fin_cases i <;> simp [one, set]
  · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [row_of_ones hM, Function.update_self, set]
    rfl

/-- Nothing is seen, so the only read-out is the payoff. -/
theorem eq_of_mem_readouts {g h : (Fin 2 → Bool) → ℝ} (hh : h ∈ readouts g ∅) : h = g := by
  obtain ⟨S, hS, w, rfl⟩ := hh
  obtain rfl := Finset.subset_empty.1 hS
  funext x
  simp [readout]

/-- **Three graphs, one behaviour.** With the payoff "two keys" every task has the same mean gain
in all three models. -/
theorem twoKeys_close {M N : TableSystem (Fin 2) fun _ => Bool}
    (hM : M = xCausesY ∨ M = independent ∨ M = yCausesX)
    (hN : N = xCausesY ∨ N = independent ∨ N = yCausesX) :
    Close 0 (readouts twoKeys ∅) M N := by
  intro h hh s
  rw [eq_of_mem_readouts hh, meanThrough_twoKeys, meanThrough_twoKeys]
  simp only [lawThrough, row_of_ones hM, row_of_ones hN, sub_self, abs_zero, le_refl]

/-- So a policy loses at most `δ` in every task under one of the three models if and only if it does
under each of them. No agent with this payoff reveals which of the three it believes in. -/
theorem twoKeys_regretAtMost {M N : TableSystem (Fin 2) fun _ => Bool}
    (hM : M = xCausesY ∨ M = independent ∨ M = yCausesX)
    (hN : N = xCausesY ∨ N = independent ∨ N = yCausesX) (π : Policy (fun _ : Fin 2 => Bool) ∅)
    (δ : ℝ) : M.RegretAtMost twoKeys π δ ↔ N.RegretAtMost twoKeys π δ :=
  ⟨fun h => h.of_close (twoKeys_close hM hN), fun h => h.of_close (twoKeys_close hN hM)⟩

/-! ### A payoff that reveals the model -/

/-- The second payoff: acting gains 2 if `x = y = 1`, and it costs 1, 3 and 2 in the states
`(0, 0)`, `(0, 1)` and `(1, 0)`. -/
noncomputable def revealing (x : Fin 2 → Bool) : ℝ :=
  if x 0 then (if x 1 then 2 else -2) else if x 1 then -3 else -1

/-- In every state both variables change the second payoff. -/
theorem revealing_changes (x : Fin 2 → Bool) (i : Fin 2) :
    revealing (Function.update x i !(x i)) ≠ revealing x := by
  fin_cases i <;> cases h0 : x 0 <;> cases h1 : x 1 <;> simp [revealing, h0, h1] <;> norm_num

/-- **Everything is revealed.** With the second payoff an agent that is optimal in every task
determines its model of the two variables, whatever the model is. -/
theorem revealing_unique {M N : TableSystem (Fin 2) fun _ => Bool}
    {π : Policy (fun _ : Fin 2 => Bool) ∅} (hM : M.RegretAtMost revealing π 0)
    (hN : N.RegretAtMost revealing π 0) : N = M := by
  have unsettled : Unsettled revealing (∅ : Finset (Fin 2)) := fun w =>
    ⟨⟨fun _ => true, by simp, by simp [revealing]⟩, fun _ => false, by simp, by simp [revealing]⟩
  refine ((agentsRevealTheirModel revealing ∅ M π).1 unsettled hM).2 (fun j x => ?_) N hN
  refine (pathTest _ M j x).2 ⟨x, fun _ _ => rfl, j, .refl, revealing,
    ⟨∅, subset_rfl, x, ?_⟩, _, revealing_changes x j⟩
  funext y
  simp [readout]

/-- The maps that set the variable `i` to 0 and leave the other one alone. -/
def lock (i : Fin 2) : Fin 2 → Bool → Bool :=
  Function.update (fun _ => id) i fun _ => false

/-- The task that sets both variables to 1 with the probability `q`, a sure gain of 2, and that
otherwise sets the variable `i` to 0 and leaves the other one alone. Nothing is shown. -/
noncomputable def lockTask (i : Fin 2) (q : Set.Icc (0 : ℝ) 1) :
    MixedTask (fun _ : Fin 2 => Bool) ∅ :=
  twoPointTask (lock i) (fun _ => true) (q := 1 - q)
    ⟨sub_nonneg.2 q.2.2, sub_le_self _ q.2.1⟩ subset_rfl

/-- An agent with the model `M` and the second payoff that is optimal in every task begins to act in
the tasks `lockTask i q` when the share `q` of the sure gain passes `q₀`. -/
def SwitchesAt (M : TableSystem (Fin 2) fun _ => Bool) (i : Fin 2) (q₀ : ℝ) : Prop :=
  ∀ π : Policy (fun _ : Fin 2 => Bool) ∅, M.RegretAtMost revealing π 0 →
    ∀ (q : Set.Icc (0 : ℝ) 1) (w : Fin 2 → Bool),
      (q₀ < q → π.act (lockTask i q) w = 1) ∧ (q < q₀ → π.act (lockTask i q) w = 0)

/-- If acting costs `m` on average when `i` is set to 0, the switch is at `m / (2 + m)`. -/
theorem switchesAt_of_mean {M : TableSystem (Fin 2) fun _ => Bool} {i : Fin 2} {m q₀ : ℝ}
    (hm : 0 < m) (mean : M.meanThrough revealing (lock i) = -m) (hq₀ : q₀ = m / (2 + m)) :
    SwitchesAt M i q₀ := by
  intro π hπ q w
  have gain : M.gainOn revealing (lockTask i q) w = q * (2 + m) - m := by
    have read : readout revealing ∅ w = revealing := by
      funext x
      simp [readout]
    rw [lockTask, gainOn_twoPointTask _ _ _ _ _ _ (by simp), read, mean]
    simp only [revealing, ite_true]
    ring
  have pos : 0 < 2 + m := by linarith
  refine ⟨fun h => hπ.act_eq_one ?_, fun h => hπ.act_eq_zero ?_⟩
  · rw [hq₀, div_lt_iff₀ pos] at h
    linarith
  · rw [hq₀, lt_div_iff₀ pos] at h
    linarith

/-- **Where the agent begins to act.** Set `x` to 0 and leave `y` alone: the switch is at `7/12` if
the agent believes in `x → y`, and at `1/2` in the two other models. Set `y` to 0 and leave `x`
alone: the switch is at `11/31` for `y → x`, and at `3/7` in the two other models. -/
theorem switchPoints :
    (SwitchesAt xCausesY 0 (7 / 12) ∧ SwitchesAt independent 0 (1 / 2) ∧
      SwitchesAt yCausesX 0 (1 / 2)) ∧
    SwitchesAt xCausesY 1 (3 / 7) ∧ SwitchesAt independent 1 (3 / 7) ∧
      SwitchesAt yCausesX 1 (11 / 31) := by
  have mean {c i : Fin 2} {r p q : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
      (hq : q ∈ Set.Icc (0 : ℝ) 1) : (causeEffect c hr hp hq).meanThrough revealing (lock i) =
        -(1 + (if i = 0 then 2 else 1) * if i = c then q else r) := by
    simp only [meanThrough, expectation, sum_states, lawThrough, Fin.prod_univ_two, pushMass,
      Fintype.sum_bool, causeEffect_row, revealing, lock]
    fin_cases c <;> fin_cases i <;> simp [bernoulliVec] <;> ring
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact switchesAt_of_mean (m := 14 / 5) (by norm_num) (by rw [xCausesY, mean]; norm_num)
      (by norm_num)
  · exact switchesAt_of_mean (m := 2) (by norm_num) (by rw [independent, mean]; norm_num)
      (by norm_num)
  · exact switchesAt_of_mean (m := 2) (by norm_num) (by rw [yCausesX, mean]; norm_num)
      (by norm_num)
  · exact switchesAt_of_mean (m := 3 / 2) (by norm_num) (by rw [xCausesY, mean]; norm_num)
      (by norm_num)
  · exact switchesAt_of_mean (m := 3 / 2) (by norm_num) (by rw [independent, mean]; norm_num)
      (by norm_num)
  · exact switchesAt_of_mean (m := 11 / 10) (by norm_num) (by rw [yCausesX, mean]; norm_num)
      (by norm_num)

/-! ### The factor 2 -/

/-- The read-out that is 1 if `y = 1`, and -1 if `y = 0`. -/
noncomputable def answer (x : Fin 2 → Bool) : ℝ :=
  if x 1 then 1 else -1

/-- The mean of the answer: first `x` gets its value, then `y`. -/
theorem meanThrough_answer {r p q : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (s : Fin 2 → Bool → Bool) :
    (causeEffect 0 hr hp hq).meanThrough answer s =
      (r * (if s 0 true then p else q) + (1 - r) * if s 0 false then p else q) *
          (if s 1 true then 1 else -1) +
        (1 - (r * (if s 0 true then p else q) + (1 - r) * if s 0 false then p else q)) *
          if s 1 false then 1 else -1 := by
  simp only [meanThrough, expectation, sum_states, lawThrough, Fin.prod_univ_two, pushMass,
    Fintype.sum_bool, causeEffect_row, answer, bernoulliVec]
  cases h₁ : s 0 true <;> cases h₂ : s 0 false <;> cases h₃ : s 1 true <;>
    cases h₄ : s 1 false <;> simp <;> ring

/-- If the two laws of `y` differ by at least `1/2`, the influence of `x` on the answer is at
least 1. -/
theorem influence_answer {r p q : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hpq : 1 / 2 ≤ p - q) (x : Fin 2 → Bool) :
    (causeEffect 0 hr hp hq).InfluenceAtLeast {answer} 0 x 1 := by
  refine ⟨answer, rfl, fun _ => id, fun i hi => (hi ?_).elim, true, false, ?_⟩
  · fin_cases i
    · exact .refl
    · exact .single (causeEffect_arrow.2 ⟨rfl, by decide, fun eq => by linarith⟩)
  · rw [meanThrough_answer, meanThrough_answer]
    simp
    linarith

/-- **The factor 2 is needed.** Let `x` be 1 with the probability `ρ`, and let `y` agree with `x`
with the probability `3/4 + e`. In the second model `x` is 1 with the probability `ρ + 4 ρ e`, and
`y` agrees with `x` with the probability `3/4`. The means of the answer differ by at most
`η = 2 e`. The influence of `x` is at least 1, and its law moves by `4 ρ e = 2 ρ η`. For `ρ` near 1
this is nearly `2 η`. -/
theorem factorTwoIsNeeded : FactorTwoIsNeeded := by
  intro r hr
  obtain ⟨ρ, hρ0, hρ1, hρr⟩ : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ r < 2 * ρ :=
    ⟨max 0 ((r + 2) / 4), le_max_left _ _, max_lt one_pos (by linarith),
      by linarith [le_max_right 0 ((r + 2) / 4)]⟩
  obtain ⟨e, he, he0⟩ : ∃ e : ℝ, e = (1 - ρ) / 8 ∧ 0 < e := ⟨_, rfl, by linarith⟩
  have h₀ : ρ ∈ Set.Icc (0 : ℝ) 1 := ⟨hρ0, hρ1.le⟩
  have h₀' : ρ + 4 * ρ * e ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by rw [he]; nlinarith⟩
  have h₁ : 3 / 4 + e ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h₂ : 1 / 4 - e ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h₁' : (3 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have h₂' : (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  refine ⟨{answer}, causeEffect 0 h₀ h₁ h₂, causeEffect 0 h₀' h₁' h₂', 2 * e, by positivity,
    fun h hh s => ?_, fun order ⟨K, h0, hlast, hstep⟩ => ?_⟩
  · obtain rfl : h = answer := hh
    rw [meanThrough_answer, meanThrough_answer]
    refine abs_le.2 ⟨?_, ?_⟩ <;> cases s 0 true <;> cases s 0 false <;> cases s 1 true <;>
      cases s 1 false <;> simp <;> nlinarith
  · -- Look at the step in which the law of `x` is replaced.
    obtain ⟨t, ht⟩ : ∃ t, order t = 0 := order.surjective 0
    have place : order.symm 0 = t := by rw [← ht, order.symm_apply_apply]
    have rows := row_eq_of_steps h0 hlast fun t i hi => (hstep t).1 i hi
    have before : (K t.castSucc).row 0 = (causeEffect 0 h₀ h₁ h₂).row 0 := by
      rw [rows, place, ite_eq_left le_rfl]
    have after : (K t.succ).row 0 = (causeEffect 0 h₀' h₁' h₂').row 0 := by
      rw [rows, place, ite_eq_right Fin.castSucc_lt_succ.not_ge]
    have influence : (K t.castSucc).InfluenceAtLeast {answer} 0 (fun _ => true) 1 := by
      have other := rows t.castSucc 1
      split_ifs at other
      · have : K t.castSucc = causeEffect 0 h₀ h₁ h₂ :=
          TableSystem.ext (funext fun i => by fin_cases i; exacts [before, other])
        exact this ▸ influence_answer h₀ h₁ h₂ (by linarith) _
      · have : K t.castSucc = causeEffect 0 h₀ h₁' h₂' :=
          TableSystem.ext (funext fun i => by fin_cases i; exacts [before, other])
        exact this ▸ influence_answer h₀ h₁' h₂' (by norm_num) _
    have moved := (hstep t).2 (fun _ => true) 1 one_pos (ht ▸ influence)
    rw [ht, before, after, causeEffect_row, causeEffect_row, totalVariation_bernoulliVec,
      ite_eq_left rfl, ite_eq_left rfl, div_one,
      show ρ - (ρ + 4 * ρ * e) = -(4 * ρ * e) by ring, abs_neg, abs_of_nonneg (by positivity)]
      at moved
    nlinarith

end ChoicesCausalModels.Causal.WorldModels.Examples
