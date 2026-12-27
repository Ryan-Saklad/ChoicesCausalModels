module

public import ChoicesCausalModels.Causal.WorldModels.SameBehaviour

@[expose] public section

/-! # From the choices of an agent to its model of the world

An agent decides whether to act. Acting is worth `g x` more than not acting in the state `x`. A task
draws maps for the variables and shows some of the variables in `O`, and a policy says for each task
and each record how likely the agent acts. From one policy that is good in every task under two
models we learn that the two models have nearly the same means of all read-outs.

* `TableSystem.RegretAtMost.gainOn_le`: a policy with regret at most `δ` loses at most `δ` by what
  it does on one record. So if acting on a record gains `c` under one model and loses `c` under the
  other, then `c ≤ 2 δ` (`abs_gainOn_le`).
* `abs_sub_le_of_regretAtMost`: a task that runs given maps with some probability and otherwise sets
  all variables to a state `z` balances the two models. With the right probability acting gains
  under the one model what it loses under the other, and this gives a bound for the difference of
  the two means.
* `optimalChoicesShowMeans` and `goodChoicesShowMeans`: for `δ = 0` the means are equal, and in
  general they agree up to `4 (1 + 1 / m) δ`.
* `agentsRevealTheirModel`: together with the theorems on models with the same or almost the same
  behaviour this says what the agent reveals about its model.
* `exists_policy_iff`: one policy for all tasks is the same as one rule for each task.
-/

namespace ChoicesCausalModels.Causal.WorldModels

open Finset
open ChoicesCausalModels.Foundations.Decision
open ChoicesCausalModels.Foundations.Probability
open TableSystem

universe u v

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {A : ι → Type v} [∀ i, Fintype (A i)]
  [∀ i, DecidableEq (A i)] {g : (∀ i, A i) → ℝ} {O : Finset ι} {M N : TableSystem ι A}
  {π : Policy A O} {δ : ℝ}

/-! ### What the agent does on one record -/

/-- What acting on the record `w` gains in the task `t`: the mean of the read-out for `w`. -/
def TableSystem.gainOn (M : TableSystem ι A) (g : (∀ i, A i) → ℝ) (t : MixedTask A O)
    (w : ∀ i, A i) : ℝ :=
  expectation t.weight fun s => M.meanThrough (readout g t.shown w) s

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] in
/-- Two states that agree on `S` show the same records on `S`. -/
theorem shows_congr {S : Finset ι} {x y : ∀ i, A i} (hxy : ∀ i ∈ S, x i = y i) (w : ∀ i, A i) :
    Shows S w x ↔ Shows S w y :=
  forall₂_congr fun i hi => by rw [hxy i hi]

/-- The policy that acts with the probability `p` when it sees the record `w`, and that does what
`π` does otherwise. -/
def Policy.changeOn (π : Policy A O) (w : ∀ i, A i) (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    Policy A O where
  act t x := if Shows t.shown w x then p else π.act t x
  act_mem t x := by
    split_ifs
    exacts [hp, π.act_mem t x]
  act_shown t x y hxy := by simp only [shows_congr hxy w, π.act_shown t hxy]

/-- **One record.** A policy with regret at most `δ` loses at most `δ` by what it does on one
record: acting there with another probability `p` does not gain more. -/
theorem TableSystem.RegretAtMost.gainOn_le (h : M.RegretAtMost g π δ) (t : MixedTask A O)
    (w : ∀ i, A i) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    (p - π.act t w) * M.gainOn g t w ≤ δ := by
  have change : M.gain g t ((π.changeOn w p hp).act t) =
      M.gain g t (π.act t) + (p - π.act t w) * M.gainOn g t w := by
    rw [gain, gain, gainOn, ← expectation_const_mul, ← expectation_add]
    refine congrArg _ (funext fun s => ?_)
    rw [meanThrough, meanThrough, meanThrough, ← expectation_const_mul, ← expectation_add]
    refine congrArg _ (funext fun x => ?_)
    simp only [Policy.changeOn, readout]
    split_ifs with hx
    · rw [π.act_shown t hx]
      ring
    · ring
  have := h t (π.changeOn w p hp)
  rw [change] at this
  linarith

/-- A policy that is optimal in every task acts for sure on a record on which acting gains. -/
theorem TableSystem.RegretAtMost.act_eq_one (h : M.RegretAtMost g π 0) {t : MixedTask A O}
    {w : ∀ i, A i} (gains : 0 < M.gainOn g t w) : π.act t w = 1 := by
  have := h.gainOn_le t w ⟨zero_le_one, le_rfl⟩
  exact (π.act_mem t w).2.antisymm (sub_nonpos.1 (nonpos_of_mul_nonpos_left this gains))

/-- A policy that is optimal in every task never acts on a record on which acting loses. -/
theorem TableSystem.RegretAtMost.act_eq_zero (h : M.RegretAtMost g π 0) {t : MixedTask A O}
    {w : ∀ i, A i} (loses : M.gainOn g t w < 0) : π.act t w = 0 := by
  have := h.gainOn_le t w ⟨le_rfl, zero_le_one⟩
  have nonneg := (π.act_mem t w).1
  by_contra hne
  nlinarith [lt_of_le_of_ne nonneg (Ne.symm hne)]

/-- **Opposite gains.** Let one policy lose at most `δ` in every task under both models. If acting
on the record `w` gains under the one model what it loses under the other, this is at most
`2 δ`. -/
theorem abs_gainOn_le (hM : M.RegretAtMost g π δ) (hN : N.RegretAtMost g π δ) (t : MixedTask A O)
    (w : ∀ i, A i) (opposite : N.gainOn g t w = -M.gainOn g t w) : |M.gainOn g t w| ≤ 2 * δ := by
  have one : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have zero : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h₁ := hM.gainOn_le t w one
  have h₂ := hM.gainOn_le t w zero
  have h₃ := hN.gainOn_le t w one
  have h₄ := hN.gainOn_le t w zero
  rw [opposite] at h₃ h₄
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The bound for the regret of a policy is not negative. -/
theorem TableSystem.RegretAtMost.nonneg (h : M.RegretAtMost g π δ) : 0 ≤ δ :=
  le_add_iff_nonneg_right _ |>.1
    (h ⟨_, isProbVec_dirac fun _ => id, ∅, empty_subset O⟩ π)

/-! ### A task that balances two models -/

/-- The task that applies the maps `s` with the probability `q`, and otherwise sets all variables
to their values in `z`. It shows the variables in `S`. -/
def twoPointTask (s : ∀ i, A i → A i) (z : ∀ i, A i) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    {S : Finset ι} (hS : S ⊆ O) : MixedTask A O where
  weight s' := q * (if s' = s then 1 else 0) + (1 - q) * (if s' = (fun i _ => z i) then 1 else 0)
  weight_law := (isProbVec_dirac s).mix (isProbVec_dirac _) hq.1 hq.2
  shown := S
  shown_subset := hS

/-- In the task with the two parts, acting on the record `w` gains the average of the mean of the
read-out under the maps `s` and of the value `g z`, if the state `z` shows `w`. -/
theorem gainOn_twoPointTask (M : TableSystem ι A) (g : (∀ i, A i) → ℝ) (s : ∀ i, A i → A i)
    (z : ∀ i, A i) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) {S : Finset ι} (hS : S ⊆ O)
    {w : ∀ i, A i} (hz : Shows S w z) : M.gainOn g (twoPointTask s z hq hS) w =
      q * M.meanThrough (readout g S w) s + (1 - q) * g z := by
  have two (F : (∀ i, A i → A i) → ℝ) :
      expectation (twoPointTask s z hq hS : MixedTask A O).weight F =
        q * F s + (1 - q) * F fun i _ => z i := by
    simp [expectation, twoPointTask, add_mul, sum_add_distrib]
  rw [gainOn, two, meanThrough_const]
  change q * M.meanThrough (readout g S w) s + (1 - q) * readout g S w z = _
  rw [readout, ite_eq_left hz]

/-- **From regret to a mean.** Let one policy lose at most `δ` in every task under both models. Let
`v` and `v'` be the means under the two models of the read-out for a record `w` on a set `S` of
variables that can be shown. Let the state `z` show `w` on `S`, and let `g z` have the opposite sign
of `v + v'`. Then `v` and `v'` differ by at most `4 δ (1 + |v + v'| / (2 |g z|))`. -/
theorem abs_sub_le_of_regretAtMost (hM : M.RegretAtMost g π δ) (hN : N.RegretAtMost g π δ)
    {S : Finset ι} (hS : S ⊆ O) {w z : ∀ i, A i} (hz : Shows S w z) (s : ∀ i, A i → A i)
    {v v' : ℝ} (hv : M.meanThrough (readout g S w) s = v)
    (hv' : N.meanThrough (readout g S w) s = v') (h0 : g z ≠ 0)
    (sign : (v + v') * g z ≤ 0) : |v - v'| ≤ 4 * δ * (1 + |v + v'| / (2 * |g z|)) := by
  have hγ : 0 < |g z| := abs_pos.2 h0
  have hpos : 0 < |g z| + |v + v'| / 2 := by positivity
  obtain ⟨q, hq⟩ : ∃ q, q = |g z| / (|g z| + |v + v'| / 2) := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; positivity
  have q1 : q ≤ 1 := by
    rw [hq, div_le_one hpos]
    linarith [abs_nonneg (v + v')]
  let t : MixedTask A O := twoPointTask s z ⟨q0.le, q1⟩ hS
  have gM : M.gainOn g t w = q * v + (1 - q) * g z := by rw [gainOn_twoPointTask _ _ _ _ _ _ hz, hv]
  have gN : N.gainOn g t w = q * v' + (1 - q) * g z := by
    rw [gainOn_twoPointTask _ _ _ _ _ _ hz, hv']
  have cancel : |g z| * (v + v') + |v + v'| * g z = 0 := by
    rcases lt_or_gt_of_ne h0 with neg | pos
    · have : 0 ≤ v + v' := by
        by_contra! lt
        exact sign.not_gt (mul_pos_of_neg_of_neg lt neg)
      rw [abs_of_neg neg, abs_of_nonneg this]
      ring
    · have : v + v' ≤ 0 := by
        by_contra! lt
        exact sign.not_gt (mul_pos lt pos)
      rw [abs_of_pos pos, abs_of_nonpos this]
      ring
  have balance : q * ((v + v') / 2) + (1 - q) * g z = 0 := by
    have : q * ((v + v') / 2) + (1 - q) * g z =
        (|g z| * (v + v') + |v + v'| * g z) / 2 / (|g z| + |v + v'| / 2) := by
      rw [hq]
      field_simp
      ring
    rw [this, cancel, zero_div, zero_div]
  have bound := abs_gainOn_le hM hN t w (by rw [gM, gN]; linarith)
  rw [gM, show q * v + (1 - q) * g z = q * ((v - v') / 2) by linarith, abs_mul, abs_of_pos q0,
    abs_div, abs_two] at bound
  have inv : (1 + |v + v'| / (2 * |g z|)) * q = 1 := by
    rw [hq]
    field_simp
  calc |v - v'| = (1 + |v + v'| / (2 * |g z|)) * (q * |v - v'|) := by
        rw [← mul_assoc, inv, one_mul]
    _ ≤ (1 + |v + v'| / (2 * |g z|)) * (4 * δ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

/-! ### Policies that are optimal in every task -/

omit [∀ i, Fintype (A i)] in
/-- A function that depends only on the variables in `S` is constant on the states that show a
record. So its product with `g` splits into one term for each record. The states that agree with `b`
outside `S` stand for the records. -/
theorem mul_eq_sum_records [Fintype (∀ i, A i)] {S : Finset ι} {r : (∀ i, A i) → ℝ}
    (hr : DependsOn r S) (g : (∀ i, A i) → ℝ) (b x : ∀ i, A i) :
    r x * g x = ∑ w with ∀ i ∉ S, w i = b i, r w * readout g S w x := by
  rw [sum_eq_single (S.piecewise x b)]
  · have shows' : Shows S (S.piecewise x b) x := fun i hi => (S.piecewise_eq_of_mem x b hi).symm
    rw [readout, ite_eq_left shows', hr shows']
  · intro w hw hne
    rw [readout, ite_eq_right fun hx => hne (funext fun i => ?_), mul_zero]
    by_cases hi : i ∈ S
    · rw [S.piecewise_eq_of_mem x b hi, hx i hi]
    · rw [S.piecewise_eq_of_notMem x b hi, (mem_filter.1 hw).2 i hi]
  · exact fun h => (h (mem_filter.2 ⟨mem_univ _, fun i => S.piecewise_eq_of_notMem x b⟩)).elim

namespace TableSystem

/-- The gain of a rule is the sum over the records of the probability of acting times what acting
gains. -/
theorem gain_eq_sum (M : TableSystem ι A) (g : (∀ i, A i) → ℝ) (t : MixedTask A O)
    {r : (∀ i, A i) → ℝ} (hr : DependsOn r t.shown) (b : ∀ i, A i) :
    M.gain g t r = ∑ w with ∀ i ∉ t.shown, w i = b i, r w * M.gainOn g t w := by
  simp only [gain, gainOn, meanThrough, mul_eq_sum_records hr g b, expectation_sum,
    expectation_const_mul]

/-- Under every model some policy is optimal in every task: act on the records on which acting
gains. -/
theorem exists_regretAtMost_zero (M : TableSystem ι A) (g : (∀ i, A i) → ℝ) (O : Finset ι) :
    ∃ π : Policy A O, M.RegretAtMost g π 0 := by
  classical
  rcases isEmpty_or_nonempty (∀ i, A i) with hA | ⟨⟨b⟩⟩
  · refine ⟨⟨fun _ _ => 0, fun _ _ => ⟨le_rfl, zero_le_one⟩, fun _ _ _ _ => rfl⟩, fun t π' => ?_⟩
    simp [gain, meanThrough_of_isEmpty]
  · let π : Policy A O :=
      { act := fun t x => if 0 < M.gainOn g t x then 1 else 0
        act_mem := fun t x => by split_ifs <;> simp
        act_shown := fun t x y hxy => by
          have : M.gainOn g t x = M.gainOn g t y := by
            have (z : ∀ i, A i) : Shows t.shown x z ↔ Shows t.shown y z :=
              forall₂_congr fun i hi => by rw [hxy i hi]
            have : readout g t.shown x = readout g t.shown y := by
              funext z
              simp only [readout, this]
            simp only [gainOn, this]
          simp only [this] }
    refine ⟨π, fun t π' => ?_⟩
    rw [add_zero, M.gain_eq_sum g t (π'.act_shown t) b, M.gain_eq_sum g t (π.act_shown t) b]
    refine sum_le_sum fun w _ => ?_
    obtain ⟨h0, h1⟩ := π'.act_mem t w
    by_cases pos : 0 < M.gainOn g t w
    · simp only [π, ite_eq_left pos]
      exact mul_le_mul_of_nonneg_right h1 pos.le
    · simp only [π, ite_eq_right pos, zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos h0 (not_lt.1 pos)

/-- If two models have the same means of all read-outs, every rule gains the same under both. -/
theorem gain_eq_of_close (h : Close 0 (readouts g O) M N) (t : MixedTask A O)
    {r : (∀ i, A i) → ℝ} (hr : DependsOn r t.shown) : N.gain g t r = M.gain g t r := by
  rcases isEmpty_or_nonempty (∀ i, A i) with hA | ⟨⟨b⟩⟩
  · simp [gain, meanThrough_of_isEmpty]
  · rw [N.gain_eq_sum g t hr b, M.gain_eq_sum g t hr b]
    have same (w : ∀ i, A i) (s : ∀ i, A i → A i) :
        N.meanThrough (readout g t.shown w) s = M.meanThrough (readout g t.shown w) s :=
      (sub_eq_zero.1 (abs_nonpos_iff.1 (h _ ⟨t.shown, t.shown_subset, w, rfl⟩ s))).symm
    simp only [gainOn, same]

/-- If two models have the same means of all read-outs, every policy has the same regret under
both. -/
theorem RegretAtMost.of_close (hM : M.RegretAtMost g π δ) (h : Close 0 (readouts g O) M N) :
    N.RegretAtMost g π δ := fun t π' => by
  rw [gain_eq_of_close h t (π'.act_shown t), gain_eq_of_close h t (π.act_shown t)]
  exact hM t π'

end TableSystem

/-! ### From choices to means -/

/-- One policy that is optimal in every task under both models shows that the means of all read-outs
are the same. -/
theorem close_of_regretAtMost_zero (unsettled : Unsettled g O) (hM : M.RegretAtMost g π 0)
    (hN : N.RegretAtMost g π 0) : Close 0 (readouts g O) M N := by
  rintro h ⟨S, hS, w, rfl⟩ s
  obtain ⟨⟨z, hz, pos⟩, z', hz', neg⟩ := unsettled w
  rcases le_total (M.meanThrough (readout g S w) s + N.meanThrough (readout g S w) s) 0
    with le | le
  · simpa using abs_sub_le_of_regretAtMost hM hN hS (fun i hi => hz i (hS hi)) s rfl rfl pos.ne'
      (mul_nonpos_of_nonpos_of_nonneg le pos.le)
  · simpa using abs_sub_le_of_regretAtMost hM hN hS (fun i hi => hz' i (hS hi)) s rfl rfl neg.ne
      (mul_nonpos_of_nonneg_of_nonpos le neg.le)

/-- **Optimal choices show the means.** -/
theorem optimalChoicesShowMeans : OptimalChoicesShowMeans := by
  intro ι _ _ A _ _ g O M N unsettled
  refine ⟨fun ⟨π, hM, hN⟩ => close_of_regretAtMost_zero unsettled hM hN, fun h => ?_⟩
  obtain ⟨π, hM⟩ := M.exists_regretAtMost_zero g O
  exact ⟨π, hM, hM.of_close h⟩

/-- **Good choices show the means approximately.** -/
theorem goodChoicesShowMeans : GoodChoicesShowMeans := by
  rintro ι _ _ A _ _ g O M N m δ hm hg unsettled ⟨π, hM, hN⟩ h ⟨S, hS, w, rfl⟩ s
  obtain ⟨⟨z, hz, pos⟩, z', hz', neg⟩ := unsettled w
  have hA : Nonempty (∀ i, A i) := ⟨w⟩
  have small (K : TableSystem ι A) : |K.meanThrough (readout g S w) s| ≤ 1 :=
    K.abs_meanThrough_le (fun x => by
      rw [readout]
      split_ifs
      · exact hg x
      · simp) s
  obtain ⟨v, hv⟩ : ∃ v, M.meanThrough (readout g S w) s = v := ⟨_, rfl⟩
  obtain ⟨v', hv'⟩ : ∃ v', N.meanThrough (readout g S w) s = v' := ⟨_, rfl⟩
  have sum : |v + v'| ≤ 2 := by
    have := (abs_add_le v v').trans (add_le_add (hv ▸ small M) (hv' ▸ small N))
    linarith
  rw [hv, hv']
  have finish {z : ∀ i, A i} (hz : Shows S w z) (hgz : m ≤ |g z|) (sign : (v + v') * g z ≤ 0) :
      |v - v'| ≤ 4 * (1 + 1 / m) * δ := by
    have hγ : 0 < |g z| := hm.trans_le hgz
    refine (abs_sub_le_of_regretAtMost hM hN hS hz s hv hv' (abs_pos.1 hγ) sign).trans ?_
    have ratio : |v + v'| / (2 * |g z|) ≤ 1 / m := by
      rw [div_le_div_iff₀ (by positivity) hm]
      nlinarith [abs_nonneg (v + v')]
    calc _ ≤ 4 * δ * (1 + 1 / m) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith [hM.nonneg])
      _ = _ := by ring
  rcases le_total (v + v') 0 with le | le
  · exact finish (fun i hi => hz i (hS hi)) (pos.trans (le_abs_self _))
      (mul_nonpos_of_nonpos_of_nonneg le (hm.le.trans pos))
  · exact finish (fun i hi => hz' i (hS hi)) ((le_neg_of_le_neg neg).trans (neg_le_abs _))
      (mul_nonpos_of_nonneg_of_nonpos le (neg.trans (neg_nonpos.2 hm.le)))

/-! ### What an agent reveals -/

/-- **What an agent reveals.** An agent that is optimal in every task determines its model if and
only if every variable matters in every situation. For an agent with small regret, two models that
fit differ by replacements of single tables, and each moves a row by at most a bound that is large
only where its variable has little influence. If the arrows of the one model are strong, the rows of
the two models can be compared directly. -/
theorem agentsRevealTheirModel : AgentsRevealTheirModel := by
  intro ι _ _ A _ _ _ g O M π
  refine ⟨fun unsettled hM => ?_, fun m δ ε hm hε hg unsettled hM N hN => ?_⟩
  · rw [← behaviourDeterminesModel]
    exact ⟨fun h N hN => h N (hM.of_close hN),
      fun h N hN => h N (close_of_regretAtMost_zero unsettled hM hN)⟩
  · have hclose := goodChoicesShowMeans g O M N m δ hm hg unsettled ⟨π, hM, hN⟩
    obtain rfl : ε = 2 * (4 * (1 + 1 / m) * δ) := by
      rw [hε]
      ring
    exact ⟨errorsDoNotPileUp _ M N _ hclose, strongArrowsSurvive _ M N _ hclose⟩

/-! ### Task by task -/

/-- A rule for the task `t`: a probability of acting for each state that depends only on the values
that the task shows. -/
def MixedTask.IsRule (t : MixedTask A O) (r : (∀ i, A i) → ℝ) : Prop :=
  (∀ x, r x ∈ Set.Icc 0 1) ∧ DependsOn r t.shown

/-- **Task by task.** Some policy loses at most `δ` in every task under both models if and only if
for every task some rule loses at most `δ` under both models. -/
theorem exists_policy_iff :
    (∃ π : Policy A O, M.RegretAtMost g π δ ∧ N.RegretAtMost g π δ) ↔
      ∀ t : MixedTask A O, ∃ r, t.IsRule r ∧ ∀ r', t.IsRule r' →
        M.gain g t r' ≤ M.gain g t r + δ ∧ N.gain g t r' ≤ N.gain g t r + δ := by
  classical
  constructor
  · rintro ⟨π, hM, hN⟩ t
    refine ⟨π.act t, ⟨π.act_mem t, π.act_shown t⟩, fun r' ⟨h01, hr'⟩ => ?_⟩
    let π' : Policy A O :=
      { act := fun t' x => if t' = t then r' x else π.act t' x
        act_mem := fun t' x => by
          split_ifs
          exacts [h01 x, π.act_mem t' x]
        act_shown := fun t' x y hxy => by
          by_cases ht : t' = t
          · subst ht
            simpa using hr' hxy
          · simpa [ht] using π.act_shown t' hxy }
    have act : π'.act t = r' := by simp [π']
    exact ⟨act ▸ hM t π', act ▸ hN t π'⟩
  · intro h
    choose r hr hbest using h
    exact ⟨⟨r, fun t => (hr t).1, fun t => (hr t).2⟩,
      fun t π' => (hbest t _ ⟨π'.act_mem t, π'.act_shown t⟩).1,
      fun t π' => (hbest t _ ⟨π'.act_mem t, π'.act_shown t⟩).2⟩

end ChoicesCausalModels.Causal.WorldModels
