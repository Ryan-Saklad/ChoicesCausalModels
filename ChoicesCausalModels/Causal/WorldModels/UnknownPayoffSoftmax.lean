module

public import ChoicesCausalModels.Causal.WorldModels.Choices
public import ChoicesCausalModels.Causal.WorldModels.UnknownPayoffSoftmaxStatement
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

public section

/-! # Path reversal, unknown payoffs, and Boltzmann policies

Proofs of the headline statements in `UnknownPayoffSoftmaxStatement`:

* `neverOnlyTheDirection`: if `i` reaches `k` in `M` and `k` reaches `i` in `N` for distinct `i`
  and `k`, then along any silent-edit path from `M` to `N` the first model where `i` no longer
  reaches `k` has neither variable reaching the other.
* `unknownPayoffApproximate` and `unknownPayoffExact`: hyperplane separation on the convex set of
  unconditioned payoff pairs recovers the payoff scale factor `c` and transfers regret across all
  observed tasks.
* `softmaxNoObs`: for Boltzmann policies with `O = ∅`, pure interventions invert the sigmoid up to
  `4 * cosh (β_max / 2) ^ 2 * ε` and recover `β * g` and the model's behaviour.
* `softmaxPureFailsWithObs`: two independent binary models with `O = {0}` and `g (x, y) = 2 y - 1`
  have identical Boltzmann policies on all pure interventions yet different behaviours.
* `softmaxTwoAnchors`: two 50/50 anchor mixtures per pure intervention and record simultaneously
  invert the conditional gain numerator and record probability, recovering `readoutsPlus g O`.
-/

namespace ChoicesCausalModels.Causal.WorldModels

open Finset
open ChoicesCausalModels.Foundations.Decision
open ChoicesCausalModels.Foundations.Probability
open TableSystem

universe u v

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {A : ι → Type v} [∀ i, Fintype (A i)]
  [∀ i, DecidableEq (A i)]

private theorem tableRecovery_of_close {H : Set ((∀ i, A i) → ℝ)} {M N : TableSystem ι A} {η : ℝ}
    (h : Close η H M N) : TableRecovery (2 * η) H M N :=
  ⟨errorsDoNotPileUp H M N η h, strongArrowsSurvive H M N η h⟩

omit [∀ i, Fintype (A i)] in
private theorem readout_empty (g : (∀ i, A i) → ℝ) (w : ∀ i, A i) : readout g ∅ w = g := by
  funext x
  simp [readout, Shows]

/-! ### Never only the direction -/

omit [Fintype ι] [∀ i, DecidableEq (A i)] in
private theorem TableSystem.not_reaches_of_reaches_of_ne (M : TableSystem ι A) {i k : ι}
    (h : M.Reaches i k) (hne : i ≠ k) : ¬ M.Reaches k i := by
  obtain ⟨rank, hrank⟩ := M.exists_rank
  intro hki
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨a, hia, hak⟩
  · exact hne rfl
  · have h1 := hrank i a hia
    have h2 := rank_le_of_reaches hrank hak
    have h3 := rank_le_of_reaches hrank hki
    omega

private theorem exists_fin_step_switch {n : ℕ} {P : Fin (n + 1) → Prop} (h0 : P 0)
    (hlast : ¬ P (Fin.last n)) : ∃ t : Fin n, P t.castSucc ∧ ¬ P t.succ := by
  induction n with
  | zero => exact (hlast (by simpa using h0)).elim
  | succ n ih =>
    by_cases h : P (Fin.last n).castSucc
    · exact ⟨Fin.last n, h, by simpa using hlast⟩
    · obtain ⟨t, ht1, ht2⟩ := ih (P := fun s => P s.castSucc) h0 h
      refine ⟨t.castSucc, ht1, ?_⟩
      rw [Fin.succ_castSucc]
      exact ht2

omit [Fintype ι] [∀ i, DecidableEq (A i)] in
private theorem reaches_or_reaches_through {K₀ K₁ : TableSystem ι A} {j : ι}
    (same : ∀ l, l ≠ j → K₁.row l = K₀.row l) {a b : ι} (hr : K₀.Reaches a b) :
    K₁.Reaches a b ∨ (K₀.Reaches a j ∧ K₁.Reaches j b) := by
  unfold Reaches at hr
  induction hr with
  | refl => exact .inl .refl
  | @tail c d hac hcd ih =>
    rcases eq_or_ne d j with rfl | hdj
    · exact .inr ⟨Relation.ReflTransGen.tail hac hcd, .refl⟩
    · have hcd' : K₁.Arrow c d := (arrow_congr (same d hdj)).2 hcd
      rcases ih with h1 | ⟨h2, h3⟩
      · exact .inl (h1.tail hcd')
      · exact .inr ⟨h2, h3.tail hcd'⟩

/-- **Never only the direction.** If two models have the same behaviour and distinct variables `i`
and `k` reach each other in opposite directions, then some model with the same behaviour has
neither reaching the other. -/
theorem neverOnlyTheDirection : NeverOnlyTheDirection := by
  intro ι _ _ A _ _ H M N i k hclose hik hki hne
  obtain ⟨order, K, h0, hlast, hstep⟩ := (sameBehaviourBySilentEdits H M N).1.1 hclose
  have allClose (s : Fin (Fintype.card ι + 1)) : Close 0 H M (K s) := by
    induction s using Fin.induction with
    | zero =>
      intro h _ f
      rw [h0, sub_self, abs_zero]
    | succ t ih => simpa using ih.trans (hstep t).close
  have hnotN : ¬ (K (Fin.last _)).Reaches i k := by
    rw [hlast]
    exact N.not_reaches_of_reaches_of_ne hki hne.symm
  obtain ⟨t, hK0, hK1⟩ := exists_fin_step_switch (P := fun s => (K s).Reaches i k)
    (by rwa [h0]) hnotN
  refine ⟨K t.succ, allClose t.succ, hK1, fun hrev => ?_⟩
  have same := (hstep t).1
  have hjk : (K t.succ).Reaches (order t) k := by
    rcases reaches_or_reaches_through same hK0 with h1 | ⟨_, h2⟩
    · exact (hK1 h1).elim
    · exact h2
  rcases reaches_or_reaches_through (fun l hl => (same l hl).symm) hrev with h1 | ⟨h2, h3⟩
  · exact (K t.castSucc).not_reaches_of_reaches_of_ne hK0 hne h1
  · rcases eq_or_ne (order t) k with heq | hne'
    · rw [heq] at h3
      exact (K t.castSucc).not_reaches_of_reaches_of_ne hK0 hne h3
    · exact (K t.succ).not_reaches_of_reaches_of_ne hjk hne' h2

/-! ### Unknown payoffs -/

private theorem convex_inv_combo {x y t s : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 0 ≤ t)
    (hs : 0 ≤ s) (hts : t + s = 1) : 1 / (t * x + s * y) ≤ t / x + s / y := by
  obtain rfl : s = 1 - t := by linarith
  have hxy : 0 < t * x + (1 - t) * y := by
    rcases eq_or_lt_of_le ht with rfl | ht'
    · linarith
    · nlinarith
  rw [← sub_nonneg]
  have hid : t / x + (1 - t) / y - 1 / (t * x + (1 - t) * y) =
      t * (1 - t) * (x - y) ^ 2 / (x * y * (t * x + (1 - t) * y)) := by
    field_simp
    ring
  rw [hid]
  positivity

private theorem exists_sep_slope {K : Set (ℝ × ℝ)} {m δ : ℝ} (hm : 0 < m) (hδ0 : 0 ≤ δ)
    (hδ : δ < m / 2) (hK : Convex ℝ K)
    (hKa : ∃ p ∈ K, m ≤ p.1) (hKb : ∃ p ∈ K, p.2 ≤ -m)
    (hdisj : ∀ p ∈ K, ¬ (0 < p.1 ∧ p.2 < 0 ∧ δ / p.1 + δ / (-p.2) < 1)) :
    ∃ c : ℝ, 0 < c ∧ ∀ p ∈ K, p.1 - c * p.2 ≤ (1 + Real.sqrt c) ^ 2 * δ := by
  let U : Set (ℝ × ℝ) := {p | 0 < p.1} ∩ {p | p.2 < 0}
  let B : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.2 < 0 ∧ δ / p.1 + δ / (-p.2) < 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_snd continuous_const)
  have hcont : ContinuousOn (fun p : ℝ × ℝ => δ / p.1 + δ / (-p.2)) U :=
    (continuousOn_const.div continuous_fst.continuousOn
        fun (p : ℝ × ℝ) (hp : p ∈ U) => hp.1.ne').add
      (continuousOn_const.div continuous_snd.neg.continuousOn
        fun (p : ℝ × ℝ) (hp : p ∈ U) => neg_ne_zero.2 hp.2.ne)
  have hB_open : IsOpen B := by
    have hBeq : B = U ∩ (fun p : ℝ × ℝ => δ / p.1 + δ / (-p.2)) ⁻¹' Set.Iio 1 := by
      ext p
      simp [B, U, and_assoc]
    rw [hBeq]
    exact hcont.isOpen_inter_preimage hU_open isOpen_Iio
  have hB_conv : Convex ℝ B := by
    intro p hp q hq t s ht hs hts
    obtain ⟨hp1, hp2, hp3⟩ := hp
    obtain ⟨hq1, hq2, hq3⟩ := hq
    have hts' : 0 < t ∨ 0 < s := by
      rcases eq_or_lt_of_le ht with rfl | ht'
      · exact .inr (by linarith)
      · exact .inl ht'
    have h1 : 0 < t * p.1 + s * q.1 := by
      rcases hts' with ht' | hs' <;> nlinarith
    have h2 : t * p.2 + s * q.2 < 0 := by
      rcases hts' with ht' | hs' <;> nlinarith
    have hinv1 := convex_inv_combo hp1 hq1 ht hs hts
    have hinv2 := convex_inv_combo (neg_pos.2 hp2) (neg_pos.2 hq2) ht hs hts
    have hmul1 : δ / (t * p.1 + s * q.1) ≤ t * (δ / p.1) + s * (δ / q.1) := by
      have := mul_le_mul_of_nonneg_left hinv1 hδ0
      simpa [mul_add, mul_div_assoc, div_eq_mul_inv, mul_comm, mul_left_comm] using this
    have hmul2 : δ / (-(t * p.2 + s * q.2)) ≤ t * (δ / (-p.2)) + s * (δ / (-q.2)) := by
      have hneg : -(t * p.2 + s * q.2) = t * (-p.2) + s * (-q.2) := by ring
      rw [hneg]
      have := mul_le_mul_of_nonneg_left hinv2 hδ0
      simpa [mul_add, mul_div_assoc, div_eq_mul_inv, mul_comm, mul_left_comm] using this
    have hstrict : t * (δ / p.1 + δ / (-p.2)) + s * (δ / q.1 + δ / (-q.2)) < 1 := by
      rcases hts' with ht' | hs'
      · have hlt1 : t * (δ / p.1 + δ / (-p.2)) < t * 1 := mul_lt_mul_of_pos_left hp3 ht'
        have hle2 : s * (δ / q.1 + δ / (-q.2)) ≤ s * 1 := mul_le_mul_of_nonneg_left hq3.le hs
        linarith
      · have hle1 : t * (δ / p.1 + δ / (-p.2)) ≤ t * 1 := mul_le_mul_of_nonneg_left hp3.le ht
        have hlt2 : s * (δ / q.1 + δ / (-q.2)) < s * 1 := mul_lt_mul_of_pos_left hq3 hs'
        linarith
    change 0 < (t • p + s • q).1 ∧ (t • p + s • q).2 < 0 ∧
      δ / (t • p + s • q).1 + δ / -(t • p + s • q).2 < 1
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    exact ⟨h1, h2, by linarith⟩
  have hdisj_set : Disjoint B K := Set.disjoint_left.2 fun p hpB hpK => hdisj p hpK hpB
  obtain ⟨f, u, hBlt, hKge⟩ := geometric_hahn_banach_open hB_conv hB_open hK hdisj_set
  let u₁ : ℝ := -f (1, 0)
  let v₁ : ℝ := f (0, 1)
  let w₁ : ℝ := -u
  have hf_eq (p : ℝ × ℝ) : f p = -(u₁ * p.1 - v₁ * p.2) := by
    have hdecomp : p = p.1 • ((1, 0) : ℝ × ℝ) + p.2 • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    conv_lhs => rw [hdecomp]
    rw [map_add, map_smul, map_smul]
    simp only [smul_eq_mul, u₁, v₁]
    ring
  have hB' : ∀ p ∈ B, w₁ < u₁ * p.1 - v₁ * p.2 := fun p hp => by
    have := hBlt p hp
    rw [hf_eq] at this
    linarith [show w₁ = -u from rfl]
  have hK' : ∀ p ∈ K, u₁ * p.1 - v₁ * p.2 ≤ w₁ := fun p hp => by
    have := hKge p hp
    rw [hf_eq] at this
    linarith [show w₁ = -u from rfl]
  have hbase_mem (t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) :
      ((2 * δ + 1 + t, -(2 * δ + 1 + s)) : ℝ × ℝ) ∈ B := by
    refine ⟨by linarith, by linarith, ?_⟩
    have h1 : δ / (2 * δ + 1 + t) ≤ δ / (2 * δ + 1) :=
      div_le_div_of_nonneg_left hδ0 (by linarith) (by linarith)
    have h2 : δ / (2 * δ + 1 + s) ≤ δ / (2 * δ + 1) :=
      div_le_div_of_nonneg_left hδ0 (by linarith) (by linarith)
    have h3 : 2 * δ / (2 * δ + 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    rw [neg_neg]
    linarith [show δ / (2 * δ + 1) + δ / (2 * δ + 1) = 2 * δ / (2 * δ + 1) by ring]
  have hu₁_nonneg : 0 ≤ u₁ := by
    by_contra! hneg
    set t : ℝ := (|w₁| + |u₁| * (2 * δ + 1) + |v₁| * (2 * δ + 1) + 1) / (-u₁)
    have ht : 0 ≤ t := div_nonneg (by positivity) (by linarith)
    have hlt := hB' _ (hbase_mem t 0 ht le_rfl)
    have hut : u₁ * t = -(|w₁| + |u₁| * (2 * δ + 1) + |v₁| * (2 * δ + 1) + 1) := by
      have hne : u₁ ≠ 0 := hneg.ne
      simp only [t]
      field_simp [hne]
    have h1 : u₁ * (2 * δ + 1) ≤ |u₁| * (2 * δ + 1) :=
      mul_le_mul_of_nonneg_right (le_abs_self u₁) (by linarith)
    have h2 : v₁ * (2 * δ + 1) ≤ |v₁| * (2 * δ + 1) :=
      mul_le_mul_of_nonneg_right (le_abs_self v₁) (by linarith)
    have h3 : -|w₁| ≤ w₁ := neg_abs_le w₁
    linarith
  have hv₁_nonneg : 0 ≤ v₁ := by
    by_contra! hneg
    set s : ℝ := (|w₁| + |u₁| * (2 * δ + 1) + |v₁| * (2 * δ + 1) + 1) / (-v₁)
    have hs : 0 ≤ s := div_nonneg (by positivity) (by linarith)
    have hlt := hB' _ (hbase_mem 0 s le_rfl hs)
    have hvs : v₁ * s = -(|w₁| + |u₁| * (2 * δ + 1) + |v₁| * (2 * δ + 1) + 1) := by
      have hne : v₁ ≠ 0 := hneg.ne
      simp only [s]
      field_simp [hne]
    have h1 : u₁ * (2 * δ + 1) ≤ |u₁| * (2 * δ + 1) :=
      mul_le_mul_of_nonneg_right (le_abs_self u₁) (by linarith)
    have h2 : v₁ * (2 * δ + 1) ≤ |v₁| * (2 * δ + 1) :=
      mul_le_mul_of_nonneg_right (le_abs_self v₁) (by linarith)
    have h3 : -|w₁| ≤ w₁ := neg_abs_le w₁
    linarith
  have hnotboth : ¬ (u₁ = 0 ∧ v₁ = 0) := by
    rintro ⟨hu0, hv0⟩
    obtain ⟨pK, hpK, _⟩ := hKa
    have h1 := hB' _ (hbase_mem 0 0 le_rfl le_rfl)
    have h2 := hK' pK hpK
    simp [hu0, hv0] at h1 h2
    linarith
  have hu₁_pos : 0 < u₁ := by
    rcases eq_or_lt_of_le hu₁_nonneg with hu0 | hpos
    · exfalso
      have hvpos : 0 < v₁ := lt_of_le_of_ne hv₁_nonneg fun hv0 => hnotboth ⟨hu0.symm, hv0.symm⟩
      set ε : ℝ := (m - δ) / 2 with hε_def
      have hε : 0 < ε := by linarith
      set a : ℝ := (2 * δ + 1) * (δ + ε) / ε
      have hmem : ((a, -(δ + ε)) : ℝ × ℝ) ∈ B := by
        refine ⟨by positivity, by linarith, ?_⟩
        rw [neg_neg]
        have h1 : δ / a = δ * ε / ((2 * δ + 1) * (δ + ε)) := by
          simp only [a]
          field_simp
        have h2 : δ * ε / ((2 * δ + 1) * (δ + ε)) < ε / (δ + ε) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          have hpos : 0 < ε * (δ + ε) := by positivity
          nlinarith
        have h3 : ε / (δ + ε) + δ / (δ + ε) = 1 := by
          rw [← add_div, add_comm, div_self (by linarith)]
        linarith
      have hlt := hB' _ hmem
      obtain ⟨pK, hpK, hpKb⟩ := hKb
      have hle := hK' pK hpK
      rw [← hu0] at hlt hle
      nlinarith
    · exact hpos
  have hv₁_pos : 0 < v₁ := by
    rcases eq_or_lt_of_le hv₁_nonneg with hv0 | hpos
    · exfalso
      set ε : ℝ := (m - δ) / 2 with hε_def
      have hε : 0 < ε := by linarith
      set b : ℝ := (2 * δ + 1) * (δ + ε) / ε
      have hmem : ((δ + ε, -b) : ℝ × ℝ) ∈ B := by
        refine ⟨by linarith, by linarith [show 0 < b by positivity], ?_⟩
        rw [neg_neg]
        have h1 : δ / b = δ * ε / ((2 * δ + 1) * (δ + ε)) := by
          simp only [b]
          field_simp
        have h2 : δ * ε / ((2 * δ + 1) * (δ + ε)) < ε / (δ + ε) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          have hpos : 0 < ε * (δ + ε) := by positivity
          nlinarith
        have h3 : δ / (δ + ε) + ε / (δ + ε) = 1 := by
          rw [← add_div, div_self (by linarith)]
        linarith
      have hlt := hB' _ hmem
      obtain ⟨pK, hpK, hpKa⟩ := hKa
      have hle := hK' pK hpK
      rw [← hv0] at hlt hle
      nlinarith
    · exact hpos
  set c : ℝ := v₁ / u₁
  have hc : 0 < c := div_pos hv₁_pos hu₁_pos
  have hw : w₁ / u₁ ≤ (1 + Real.sqrt c) ^ 2 * δ := by
    by_contra! hlt
    set ε : ℝ := (w₁ / u₁ - (1 + Real.sqrt c) ^ 2 * δ) / (1 + Real.sqrt c) ^ 2
    have hden : 0 < (1 + Real.sqrt c) ^ 2 := by positivity
    have hε : 0 < ε := div_pos (by linarith) hden
    have hsq : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
    set a : ℝ := (δ + ε) * (1 + Real.sqrt c)
    set b : ℝ := -((δ + ε) * (1 + 1 / Real.sqrt c))
    have hmem : ((a, b) : ℝ × ℝ) ∈ B := by
      refine ⟨by positivity, by linarith [show 0 < (δ + ε) * (1 + 1 / Real.sqrt c) by positivity],
        ?_⟩
      have hsum : δ / a + δ / (-b) = δ / (δ + ε) := by
        simp only [a, b, neg_neg]
        have hsq0 : Real.sqrt c ≠ 0 := hsq.ne'
        field_simp
        ring
      rw [hsum, div_lt_one (by linarith)]
      linarith
    have h1 := hB' _ hmem
    have h2 : w₁ / u₁ < a - c * b := by
      rw [div_lt_iff₀ hu₁_pos]
      have : u₁ * (a - c * b) = u₁ * a - v₁ * b := by
        simp only [c]
        field_simp
      linarith
    have hval : a - c * b = (δ + ε) * (1 + Real.sqrt c) ^ 2 := by
      simp only [a, b]
      have hsq0 : Real.sqrt c ≠ 0 := hsq.ne'
      have hsq2 : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
      field_simp
      nlinarith [hsq2]
    have heq : (δ + ε) * (1 + Real.sqrt c) ^ 2 = w₁ / u₁ := by
      simp only [ε]
      field_simp
      ring
    linarith
  refine ⟨c, hc, fun p hp => ?_⟩
  have h1 := hK' p hp
  have h2 : p.1 - c * p.2 = (u₁ * p.1 - v₁ * p.2) / u₁ := by
    simp only [c]
    field_simp
  rw [h2]
  exact (div_le_div_of_nonneg_right h1 hu₁_pos.le).trans hw

private theorem TableSystem.gain_const_mul (M : TableSystem ι A) (g : (∀ i, A i) → ℝ)
    {O : Finset ι} (t : MixedTask A O) (act : (∀ i, A i) → ℝ) (c : ℝ) :
    M.gain (fun x => c * g x) t act = c * M.gain g t act := by
  simp only [gain, meanThrough, ← expectation_const_mul]
  refine congrArg _ (funext fun s => ?_)
  refine congrArg _ (funext fun x => ?_)
  ring

private theorem TableSystem.regretAtMost_of_approx_payoff [Nonempty (∀ i, A i)]
    {M : TableSystem ι A} {g g' : (∀ i, A i) → ℝ} {O : Finset ι} {π : Policy A O}
    {δ c η₀ : ℝ} (hc : 0 ≤ c) (hM : M.RegretAtMost g' π δ)
    (happrox : ∀ x, |g x - c * g' x| ≤ η₀) :
    M.RegretAtMost g π (c * δ + η₀) := by
  intro t π'
  have hdiff : M.gain g t (π'.act t) - M.gain g t (π.act t) =
      c * (M.gain g' t (π'.act t) - M.gain g' t (π.act t)) +
        expectation t.weight fun s =>
          M.meanThrough (fun x => (π'.act t x - π.act t x) * (g x - c * g' x)) s := by
    rw [mul_sub, ← M.gain_const_mul g' t (π'.act t) c, ← M.gain_const_mul g' t (π.act t) c]
    simp only [gain, ← expectation_sub, ← expectation_add]
    refine congrArg _ (funext fun s => ?_)
    simp only [meanThrough, ← expectation_sub, ← expectation_add]
    refine congrArg _ (funext fun x => ?_)
    ring
  have h1 : c * (M.gain g' t (π'.act t) - M.gain g' t (π.act t)) ≤ c * δ :=
    mul_le_mul_of_nonneg_left (by linarith [hM t π']) hc
  have h2 : |expectation t.weight fun s =>
      M.meanThrough (fun x => (π'.act t x - π.act t x) * (g x - c * g' x)) s| ≤ η₀ := by
    refine abs_expectation_le_of_abs_le t.weight_law fun s => M.abs_meanThrough_le (fun x => ?_) s
    obtain ⟨h10, h11⟩ := π'.act_mem t x
    obtain ⟨h20, h21⟩ := π.act_mem t x
    have hact : |π'.act t x - π.act t x| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    rw [abs_mul]
    calc |π'.act t x - π.act t x| * |g x - c * g' x|
        ≤ 1 * η₀ := mul_le_mul hact (happrox x) (abs_nonneg _) zero_le_one
      _ = η₀ := one_mul η₀
  linarith [(abs_le.1 h2).2]

/-- **Unknown payoffs, approximate recovery.** Under bounded payoffs and margin `m ∈ (0, 1]`, a
shared `δ`-suboptimal policy with `δ < m / 2` recovers `g` up to a positive scalar `c` and
transfers regret and all approximate model-recovery bounds directly. -/
theorem unknownPayoffApproximate : UnknownPayoffApproximate := by
  intro ι _ _ A _ _ g g' O M N π m δ hm hm1 hδ hg hg' hu hu' hM hN
  have hδ0 : 0 ≤ δ := hM.nonneg
  set Cmax : ℝ := (1 + 2 * δ) / (m - 2 * δ)
  set η₀ : ℝ := (1 + 1 / m) * (1 + Real.sqrt Cmax) ^ 2 * δ
  have hden : 0 < m - 2 * δ := by linarith
  have hCmax_ge_one : 1 ≤ Cmax := by
    rw [one_le_div hden]
    linarith
  have hCmax_pos : 0 < Cmax := zero_lt_one.trans_le hCmax_ge_one
  rcases isEmpty_or_nonempty (∀ i, A i) with hA | hA
  · refine ⟨1, ⟨inv_le_one_of_one_le₀ hCmax_ge_one, hCmax_ge_one⟩, fun x => isEmptyElim x, ?_⟩
    set δ' : ℝ := max δ (1 * δ + η₀)
    have hδ'0 : 0 ≤ δ' := le_trans hδ0 (le_max_left _ _)
    have hM' : M.RegretAtMost g π δ' := fun t π' => by
      simp [gain, meanThrough_of_isEmpty, hδ'0]
    have hN' : N.RegretAtMost g π δ' := fun t π' => by
      simp [gain, meanThrough_of_isEmpty, hδ'0]
    have hclose : Close (4 * (1 + 1 / m) * δ') (readouts g O) M N :=
      goodChoicesShowMeans g O M N m δ' hm hg hu ⟨π, hM', hN'⟩
    have hrec : TableRecovery (8 * (1 + 1 / m) * δ') (readouts g O) M N := by
      have : 8 * (1 + 1 / m) * δ' = 2 * (4 * (1 + 1 / m) * δ') := by ring
      rw [this]
      exact tableRecovery_of_close hclose
    exact ⟨hM', hN', hclose, hrec⟩
  · have ⟨w₀⟩ := hA
    let K : Set (ℝ × ℝ) :=
      {p | ∃ w : (∀ i, A i → A i) → ℝ, IsProbVec w ∧
        p = (expectation w (M.meanThrough g), expectation w (N.meanThrough g'))}
    have hK_conv : Convex ℝ K := by
      rintro p ⟨w₁, hw₁, rfl⟩ q ⟨w₂, hw₂, rfl⟩ t s ht hs hts
      obtain rfl : s = 1 - t := by linarith
      refine ⟨fun f => t * w₁ f + (1 - t) * w₂ f, hw₁.mix hw₂ ht (by linarith), ?_⟩
      ext <;> simp [expectation, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
    have hK_det (z : ∀ i, A i) : (g z, g' z) ∈ K := by
      refine ⟨fun s => if s = (fun i _ => z i) then 1 else 0, isProbVec_dirac _, ?_⟩
      ext <;> simp [expectation, meanThrough_const]
    have hK_bound : ∀ p ∈ K, |p.1| ≤ 1 ∧ |p.2| ≤ 1 := by
      rintro p ⟨w, hw, rfl⟩
      exact ⟨abs_expectation_le_of_abs_le hw fun s => M.abs_meanThrough_le hg s,
        abs_expectation_le_of_abs_le hw fun s => N.abs_meanThrough_le hg' s⟩
    have hK_a_hi : ∃ p ∈ K, m ≤ p.1 := by
      obtain ⟨⟨z, _, hz⟩, _⟩ := hu w₀
      exact ⟨(g z, g' z), hK_det z, hz⟩
    have hK_a_lo : ∃ p ∈ K, p.1 ≤ -m := by
      obtain ⟨_, z, _, hz⟩ := hu w₀
      exact ⟨(g z, g' z), hK_det z, hz⟩
    have hK_b_hi : ∃ p ∈ K, m ≤ p.2 := by
      obtain ⟨⟨z, _, hz⟩, _⟩ := hu' w₀
      exact ⟨(g z, g' z), hK_det z, hz⟩
    have hK_b_lo : ∃ p ∈ K, p.2 ≤ -m := by
      obtain ⟨_, z, _, hz⟩ := hu' w₀
      exact ⟨(g z, g' z), hK_det z, hz⟩
    have hgainOn_empty (M' : TableSystem ι A) (f : (∀ i, A i) → ℝ) (w : (∀ i, A i → A i) → ℝ)
        (hw : IsProbVec w) :
        M'.gainOn f ⟨w, hw, ∅, empty_subset O⟩ w₀ = expectation w (M'.meanThrough f) := by
      simp [gainOn, readout_empty]
    have hdisj_pos : ∀ p ∈ K, ¬ (0 < p.1 ∧ p.2 < 0 ∧ δ / p.1 + δ / (-p.2) < 1) := by
      rintro p ⟨w, hw, rfl⟩ ⟨ha, hb, hlt⟩
      let t : MixedTask A O := ⟨w, hw, ∅, empty_subset O⟩
      have h1 := hM.gainOn_le t w₀ ⟨zero_le_one, le_rfl⟩
      have h2 := hN.gainOn_le t w₀ ⟨le_rfl, zero_le_one⟩
      rw [hgainOn_empty M g w hw] at h1
      rw [hgainOn_empty N g' w hw] at h2
      have h1' : 1 - π.act t w₀ ≤ δ / expectation w (M.meanThrough g) :=
        (le_div_iff₀ ha).2 h1
      have h2' : π.act t w₀ ≤ δ / (-expectation w (N.meanThrough g')) :=
        (le_div_iff₀ (neg_pos.2 hb)).2 (by linarith)
      linarith
    have hdisj_neg : ∀ p ∈ K, ¬ (p.1 < 0 ∧ 0 < p.2 ∧ δ / (-p.1) + δ / p.2 < 1) := by
      rintro p ⟨w, hw, rfl⟩ ⟨ha, hb, hlt⟩
      let t : MixedTask A O := ⟨w, hw, ∅, empty_subset O⟩
      have h1 := hM.gainOn_le t w₀ ⟨le_rfl, zero_le_one⟩
      have h2 := hN.gainOn_le t w₀ ⟨zero_le_one, le_rfl⟩
      rw [hgainOn_empty M g w hw] at h1
      rw [hgainOn_empty N g' w hw] at h2
      have h1' : π.act t w₀ ≤ δ / (-expectation w (M.meanThrough g)) :=
        (le_div_iff₀ (neg_pos.2 ha)).2 (by linarith)
      have h2' : 1 - π.act t w₀ ≤ δ / expectation w (N.meanThrough g') :=
        (le_div_iff₀ hb).2 h2
      linarith
    obtain ⟨c₁, hc₁, hsep₁⟩ := exists_sep_slope hm hδ0 hδ hK_conv hK_a_hi hK_b_lo hdisj_pos
    let negMap : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ := -LinearMap.id
    have hneg_fst (p : ℝ × ℝ) : (negMap p).1 = -p.1 := rfl
    have hneg_snd (p : ℝ × ℝ) : (negMap p).2 = -p.2 := rfl
    have hnegK_conv : Convex ℝ (negMap '' K) := hK_conv.linear_image negMap
    obtain ⟨c₂, hc₂, hsep₂'⟩ := exists_sep_slope hm hδ0 hδ hnegK_conv
      (by
        obtain ⟨p, hp, hpa⟩ := hK_a_lo
        exact ⟨negMap p, ⟨p, hp, rfl⟩, by rw [hneg_fst]; linarith⟩)
      (by
        obtain ⟨p, hp, hpb⟩ := hK_b_hi
        exact ⟨negMap p, ⟨p, hp, rfl⟩, by rw [hneg_snd]; linarith⟩)
      (by
        rintro _ ⟨p, hp, rfl⟩ ⟨h1, h2, h3⟩
        simp only [hneg_fst, hneg_snd, neg_neg] at h1 h2 h3
        exact hdisj_neg p hp ⟨by linarith, by linarith, h3⟩)
    have hsep₂ : ∀ p ∈ K, c₂ * p.2 - p.1 ≤ (1 + Real.sqrt c₂) ^ 2 * δ := fun p hp => by
      have := hsep₂' (negMap p) ⟨p, hp, rfl⟩
      rw [hneg_fst, hneg_snd] at this
      linarith
    have hsq_le (x : ℝ) (hx : 0 ≤ x) : (1 + Real.sqrt x) ^ 2 ≤ 2 * (1 + x) := by
      have : 0 ≤ (1 - Real.sqrt x) ^ 2 := sq_nonneg _
      nlinarith [Real.sq_sqrt hx]
    have hc₁_le : c₁ ≤ Cmax := by
      obtain ⟨p, hp, hpb⟩ := hK_b_lo
      have hpa : -1 ≤ p.1 := (abs_le.1 (hK_bound p hp).1).1
      have h1 := hsep₁ p hp
      have h2 := hsq_le c₁ hc₁.le
      rw [le_div_iff₀ hden]
      nlinarith
    have hc₁_ge : Cmax⁻¹ ≤ c₁ := by
      obtain ⟨p, hp, hpa⟩ := hK_a_hi
      have hpb : p.2 ≤ 1 := (abs_le.1 (hK_bound p hp).2).2
      have h1 := hsep₁ p hp
      have h2 := hsq_le c₁ hc₁.le
      have hinv : Cmax⁻¹ = (m - 2 * δ) / (1 + 2 * δ) := by simp [Cmax]
      rw [hinv, div_le_iff₀ (by linarith)]
      nlinarith
    have hc₂_le : c₂ ≤ Cmax := by
      obtain ⟨p, hp, hpb⟩ := hK_b_hi
      have hpa : p.1 ≤ 1 := (abs_le.1 (hK_bound p hp).1).2
      have h1 := hsep₂ p hp
      have h2 := hsq_le c₂ hc₂.le
      rw [le_div_iff₀ hden]
      nlinarith
    have hc₂_ge : Cmax⁻¹ ≤ c₂ := by
      obtain ⟨p, hp, hpa⟩ := hK_a_lo
      have hpb : -1 ≤ p.2 := (abs_le.1 (hK_bound p hp).2).1
      have h1 := hsep₂ p hp
      have h2 := hsq_le c₂ hc₂.le
      have hinv : Cmax⁻¹ = (m - 2 * δ) / (1 + 2 * δ) := by simp [Cmax]
      rw [hinv, div_le_iff₀ (by linarith)]
      nlinarith
    have hsqrt₁ : (1 + Real.sqrt c₁) ^ 2 ≤ (1 + Real.sqrt Cmax) ^ 2 := by
      have : Real.sqrt c₁ ≤ Real.sqrt Cmax := Real.sqrt_le_sqrt hc₁_le
      nlinarith [Real.sqrt_nonneg c₁, Real.sqrt_nonneg Cmax]
    have hsqrt₂ : (1 + Real.sqrt c₂) ^ 2 ≤ (1 + Real.sqrt Cmax) ^ 2 := by
      have : Real.sqrt c₂ ≤ Real.sqrt Cmax := Real.sqrt_le_sqrt hc₂_le
      nlinarith [Real.sqrt_nonneg c₂, Real.sqrt_nonneg Cmax]
    have hdiff_b (p : ℝ × ℝ) (hp : p ∈ K) :
        (c₂ - c₁) * p.2 ≤ 2 * (1 + Real.sqrt Cmax) ^ 2 * δ := by
      have h1 := hsep₁ p hp
      have h2 := hsep₂ p hp
      nlinarith
    have hcdiff : |c₂ - c₁| ≤ (2 / m) * (1 + Real.sqrt Cmax) ^ 2 * δ := by
      rw [abs_le]
      constructor
      · rcases le_total c₁ c₂ with hle | hle
        · linarith [show 0 ≤ (2 / m) * (1 + Real.sqrt Cmax) ^ 2 * δ by positivity]
        · obtain ⟨p, hp, hpb⟩ := hK_b_lo
          have h1 := hdiff_b p hp
          have h2 : (c₁ - c₂) * m ≤ 2 * (1 + Real.sqrt Cmax) ^ 2 * δ := by nlinarith
          rw [neg_le, show -(c₂ - c₁) = c₁ - c₂ by ring]
          have h3 : (2 / m) * (1 + Real.sqrt Cmax) ^ 2 * δ =
              (2 * (1 + Real.sqrt Cmax) ^ 2 * δ) / m := by ring
          rw [h3, le_div_iff₀ hm]
          exact h2
      · rcases le_total c₂ c₁ with hle | hle
        · linarith [show 0 ≤ (2 / m) * (1 + Real.sqrt Cmax) ^ 2 * δ by positivity]
        · obtain ⟨p, hp, hpb⟩ := hK_b_hi
          have h1 := hdiff_b p hp
          have h2 : (c₂ - c₁) * m ≤ 2 * (1 + Real.sqrt Cmax) ^ 2 * δ := by nlinarith
          have h3 : (2 / m) * (1 + Real.sqrt Cmax) ^ 2 * δ =
              (2 * (1 + Real.sqrt Cmax) ^ 2 * δ) / m := by ring
          rw [h3, le_div_iff₀ hm]
          exact h2
    set c : ℝ := (c₁ + c₂) / 2 with hc_def
    have hc_mem : c ∈ Set.Icc Cmax⁻¹ Cmax := ⟨by linarith, by linarith⟩
    have hc_pos : 0 < c := by linarith
    have hK_approx : ∀ p ∈ K, |p.1 - c * p.2| ≤ η₀ := fun p hp => by
      have hpb : |p.2| ≤ 1 := (hK_bound p hp).2
      have hmid : |(c₁ - c₂) / 2 * p.2| ≤ (1 / m) * (1 + Real.sqrt Cmax) ^ 2 * δ := by
        rw [abs_mul, abs_div, abs_two, abs_sub_comm]
        calc |c₂ - c₁| / 2 * |p.2| ≤ |c₂ - c₁| / 2 * 1 :=
              mul_le_mul_of_nonneg_left hpb (by positivity)
          _ ≤ ((2 / m) * (1 + Real.sqrt Cmax) ^ 2 * δ) / 2 := by linarith
          _ = (1 / m) * (1 + Real.sqrt Cmax) ^ 2 * δ := by ring
      have hmid_le : (c₁ - c₂) / 2 * p.2 ≤ (1 / m) * (1 + Real.sqrt Cmax) ^ 2 * δ :=
        (abs_le.1 hmid).2
      have hmid_ge : -((1 / m) * (1 + Real.sqrt Cmax) ^ 2 * δ) ≤ (c₁ - c₂) / 2 * p.2 :=
        (abs_le.1 hmid).1
      have hup : p.1 - c * p.2 ≤ η₀ := by
        have h1 := hsep₁ p hp
        have hdecomp : p.1 - c * p.2 = (p.1 - c₁ * p.2) + (c₁ - c₂) / 2 * p.2 := by
          simp only [c]; ring
        have hη : η₀ = (1 + Real.sqrt Cmax) ^ 2 * δ + (1 / m) * (1 + Real.sqrt Cmax) ^ 2 * δ := by
          simp only [η₀]; ring
        nlinarith
      have hlo : c * p.2 - p.1 ≤ η₀ := by
        have h2 := hsep₂ p hp
        have hdecomp : c * p.2 - p.1 = (c₂ * p.2 - p.1) + (c₁ - c₂) / 2 * p.2 := by
          simp only [c]; ring
        have hη : η₀ = (1 + Real.sqrt Cmax) ^ 2 * δ + (1 / m) * (1 + Real.sqrt Cmax) ^ 2 * δ := by
          simp only [η₀]; ring
        nlinarith
      exact abs_le.2 ⟨by linarith, hup⟩
    have hg_approx : ∀ x, |g x - c * g' x| ≤ η₀ := fun x => hK_approx _ (hK_det x)
    set δ' : ℝ := max δ (c * δ + η₀)
    have hM' : M.RegretAtMost g π δ' := fun t π' => by
      linarith [hM t π', le_max_left δ (c * δ + η₀)]
    have hN' : N.RegretAtMost g π δ' := fun t π' => by
      linarith [N.regretAtMost_of_approx_payoff hc_pos.le hN hg_approx t π',
        le_max_right δ (c * δ + η₀)]
    have hclose : Close (4 * (1 + 1 / m) * δ') (readouts g O) M N :=
      goodChoicesShowMeans g O M N m δ' hm hg hu ⟨π, hM', hN'⟩
    have hrec : TableRecovery (8 * (1 + 1 / m) * δ') (readouts g O) M N := by
      have : 8 * (1 + 1 / m) * δ' = 2 * (4 * (1 + 1 / m) * δ') := by ring
      rw [this]
      exact tableRecovery_of_close hclose
    exact ⟨c, hc_mem, hg_approx, hM', hN', hclose, hrec⟩

private theorem TableSystem.regretAtMost_const_mul {M : TableSystem ι A} {g : (∀ i, A i) → ℝ}
    {O : Finset ι} {π : Policy A O} {c : ℝ} (hc : 0 ≤ c) (h : M.RegretAtMost g π 0) :
    M.RegretAtMost (fun x => c * g x) π 0 := fun t π' => by
  rw [add_zero, M.gain_const_mul, M.gain_const_mul]
  exact mul_le_mul_of_nonneg_left (by simpa using h t π') hc

/-- **Unknown payoffs, exact recovery.** Constant-sign payoffs admit a universal optimal constant
policy; otherwise, for unsettled payoffs `g` and `g'`, a shared optimal policy exists if and only
if `g' = c * g` for some `c > 0` and `M` and `N` have the same behaviour under `g`. -/
theorem unknownPayoffExact : UnknownPayoffExact := by
  intro ι _ _ A _ _ g g' O M N
  constructor
  · rintro (hpos | hneg)
    · refine ⟨1, ⟨zero_le_one, le_rfl⟩, fun K t π' => ?_⟩
      rw [add_zero]
      simp only [gain, expectation, meanThrough, constPolicy]
      refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
        (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (K.lawThrough_nonneg s x))
        (t.weight_law.nonneg s)
      have := (π'.act_mem t x).2
      nlinarith [hpos x]
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, fun K t π' => ?_⟩
      rw [add_zero]
      simp only [gain, expectation, meanThrough, constPolicy]
      refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
        (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (K.lawThrough_nonneg s x))
        (t.weight_law.nonneg s)
      have := (π'.act_mem t x).1
      nlinarith [hneg x]
  · intro hu hu'
    constructor
    · rintro ⟨π, hM, hN⟩
      rcases isEmpty_or_nonempty (∀ i, A i) with hA | hA
      · refine ⟨1, zero_lt_one, funext fun x => isEmptyElim x, fun h _ s => ?_⟩
        rw [meanThrough_of_isEmpty, meanThrough_of_isEmpty, sub_self, abs_zero]
      · have ⟨w₀⟩ := hA
        let S : ℝ := univ.sup' univ_nonempty fun x => |g x|
        let S' : ℝ := univ.sup' univ_nonempty fun x => |g' x|
        have hS : 0 < S := by
          obtain ⟨⟨x, _, hx⟩, _⟩ := hu w₀
          exact (abs_pos.2 hx.ne').trans_le (le_sup' (fun y => |g y|) (mem_univ x))
        have hS' : 0 < S' := by
          obtain ⟨⟨x, _, hx⟩, _⟩ := hu' w₀
          exact (abs_pos.2 hx.ne').trans_le (le_sup' (fun y => |g' y|) (mem_univ x))
        let g₁ : (∀ i, A i) → ℝ := fun x => S⁻¹ * g x
        let g₁' : (∀ i, A i) → ℝ := fun x => S'⁻¹ * g' x
        have hg₁ : ∀ x, |g₁ x| ≤ 1 := fun x => by
          simp only [g₁, abs_mul, abs_of_pos (inv_pos.2 hS)]
          rw [inv_mul_le_iff₀ hS, mul_one]
          exact le_sup' (fun y => |g y|) (mem_univ x)
        have hg₁' : ∀ x, |g₁' x| ≤ 1 := fun x => by
          simp only [g₁', abs_mul, abs_of_pos (inv_pos.2 hS')]
          rw [inv_mul_le_iff₀ hS', mul_one]
          exact le_sup' (fun y => |g' y|) (mem_univ x)
        have hM₁ : M.RegretAtMost g₁ π 0 := M.regretAtMost_const_mul (inv_pos.2 hS).le hM
        have hN₁ : N.RegretAtMost g₁' π 0 := N.regretAtMost_const_mul (inv_pos.2 hS').le hN
        choose x₁ hx₁ hx₁p using fun w => (hu w).1
        choose x₂ hx₂ hx₂n using fun w => (hu w).2
        choose y₁ hy₁ hy₁p using fun w => (hu' w).1
        choose y₂ hy₂ hy₂n using fun w => (hu' w).2
        let marg (w : ∀ i, A i) : ℝ :=
          min (min (g₁ (x₁ w)) (-g₁ (x₂ w))) (min (g₁' (y₁ w)) (-g₁' (y₂ w)))
        let m : ℝ := univ.inf' univ_nonempty marg
        have hm : 0 < m := by
          rw [lt_inf'_iff]
          intro w _
          simp only [marg, lt_min_iff, g₁, g₁']
          refine ⟨⟨mul_pos (inv_pos.2 hS) (hx₁p w), ?_⟩,
            ⟨mul_pos (inv_pos.2 hS') (hy₁p w), ?_⟩⟩
          · have := mul_neg_of_pos_of_neg (inv_pos.2 hS) (hx₂n w)
            linarith
          · have := mul_neg_of_pos_of_neg (inv_pos.2 hS') (hy₂n w)
            linarith
        have hm1 : m ≤ 1 := by
          have h1 : m ≤ marg w₀ := inf'_le marg (mem_univ w₀)
          have h2 : marg w₀ ≤ g₁ (x₁ w₀) := (min_le_left _ _).trans (min_le_left _ _)
          have h3 : g₁ (x₁ w₀) ≤ 1 := (abs_le.1 (hg₁ (x₁ w₀))).2
          linarith
        have hu₁ : UnsettledBy m g₁ O := fun w => by
          have hmw : m ≤ marg w := inf'_le marg (mem_univ w)
          refine ⟨⟨x₁ w, hx₁ w, hmw.trans ((min_le_left _ _).trans (min_le_left _ _))⟩,
            ⟨x₂ w, hx₂ w, ?_⟩⟩
          have : m ≤ -g₁ (x₂ w) := hmw.trans ((min_le_left _ _).trans (min_le_right _ _))
          linarith
        have hu₁' : UnsettledBy m g₁' O := fun w => by
          have hmw : m ≤ marg w := inf'_le marg (mem_univ w)
          refine ⟨⟨y₁ w, hy₁ w, hmw.trans ((min_le_right _ _).trans (min_le_left _ _))⟩,
            ⟨y₂ w, hy₂ w, ?_⟩⟩
          have : m ≤ -g₁' (y₂ w) := hmw.trans ((min_le_right _ _).trans (min_le_right _ _))
          linarith
        obtain ⟨c₀, ⟨hc₀_lo, _⟩, happrox, _⟩ :=
          unknownPayoffApproximate g₁ g₁' O M N π m 0 hm hm1 (by linarith) hg₁ hg₁' hu₁ hu₁' hM₁ hN₁
        have hc₀_pos : 0 < c₀ :=
          lt_of_lt_of_le (by rw [mul_zero, add_zero, sub_zero, inv_div]; positivity) hc₀_lo
        let c : ℝ := S' / (c₀ * S)
        have hc : 0 < c := by positivity
        have hg_eq : g' = fun x => c * g x := by
          funext x
          have hx0 : |g₁ x - c₀ * g₁' x| ≤ 0 := by simpa using happrox x
          have hxeq : g₁ x = c₀ * g₁' x := sub_eq_zero.1 (abs_nonpos_iff.1 hx0)
          simp only [g₁, g₁', c] at hxeq ⊢
          have hS0 : S ≠ 0 := hS.ne'
          have hS'0 : S' ≠ 0 := hS'.ne'
          have hc₀0 : c₀ ≠ 0 := hc₀_pos.ne'
          field_simp at hxeq ⊢
          nlinarith
        have hNg : N.RegretAtMost g π 0 := by
          have hg_back : g = fun x => c⁻¹ * g' x := by
            funext x
            rw [hg_eq]
            field_simp [hc.ne']
          rw [hg_back]
          exact N.regretAtMost_const_mul (inv_pos.2 hc).le hN
        exact ⟨c, hc, hg_eq, close_of_regretAtMost_zero hu hM hNg⟩
    · rintro ⟨c, hc, rfl, hclose⟩
      obtain ⟨π, hM, hN⟩ := (optimalChoicesShowMeans g O M N hu).2 hclose
      exact ⟨π, hM, N.regretAtMost_const_mul hc.le hN⟩

/-! ### Boltzmann/softmax policies: analytic and algebraic tools -/

private theorem deriv_sigmoid_eq_cosh (z : ℝ) :
    Real.sigmoid z * (1 - Real.sigmoid z) = (4 * Real.cosh (z / 2) ^ 2)⁻¹ := by
  rw [Real.sigmoid_def, Real.cosh_eq]
  have h1 : Real.exp (z / 2) * Real.exp (-(z / 2)) = 1 := by
    rw [← Real.exp_add]
    simp
  have h2 : Real.exp (-(z / 2)) * Real.exp (-(z / 2)) = Real.exp (-z) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h3 : Real.exp (z / 2) * Real.exp (z / 2) = Real.exp z := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h4 : Real.exp z * Real.exp (-z) = 1 := by
    rw [← Real.exp_add]
    simp
  have hne1 : 1 + Real.exp (-z) ≠ 0 := by positivity
  have hne2 : Real.exp (z / 2) + Real.exp (-(z / 2)) ≠ 0 := by positivity
  field_simp
  have hsq : (Real.exp (z / 2) + Real.exp (-(z / 2))) ^ 2 = Real.exp z + 2 + Real.exp (-z) := by
    nlinarith [h1, h2, h3]
  rw [hsq]
  nlinarith [h4]

private theorem sub_le_of_sigmoid_sub_le {a b βmax ε : ℝ} (hab : a < b) (ha : |a| ≤ βmax)
    (hb : |b| ≤ βmax) (h : Real.sigmoid b - Real.sigmoid a ≤ ε) :
    b - a ≤ 4 * Real.cosh (βmax / 2) ^ 2 * ε := by
  obtain ⟨ζ, ⟨hζa, hζb⟩, hslope⟩ := exists_hasDerivAt_eq_slope Real.sigmoid
    (fun x => Real.sigmoid x * (1 - Real.sigmoid x)) hab
    continuous_sigmoid.continuousOn fun x _ => Real.hasDerivAt_sigmoid x
  have hβ : 0 ≤ βmax := (abs_nonneg a).trans ha
  have hζ : |ζ| ≤ βmax := abs_le.2 ⟨by linarith [(abs_le.1 ha).1], by linarith [(abs_le.1 hb).2]⟩
  have hcosh_le : Real.cosh (ζ / 2) ≤ Real.cosh (βmax / 2) := by
    rw [Real.cosh_le_cosh, abs_div, abs_div, abs_two, abs_of_nonneg hβ]
    exact div_le_div_of_nonneg_right hζ zero_le_two
  have hsq_le : 4 * Real.cosh (ζ / 2) ^ 2 ≤ 4 * Real.cosh (βmax / 2) ^ 2 := by
    have hpos := Real.cosh_pos (ζ / 2)
    nlinarith
  rw [deriv_sigmoid_eq_cosh ζ] at hslope
  have hba : 0 < b - a := sub_pos.2 hab
  have hsig : 0 ≤ Real.sigmoid b - Real.sigmoid a :=
    sub_nonneg.2 (Real.sigmoid_strictMono hab).le
  have hfactor : b - a = 4 * Real.cosh (ζ / 2) ^ 2 * (Real.sigmoid b - Real.sigmoid a) := by
    have hpos : 4 * Real.cosh (ζ / 2) ^ 2 ≠ 0 := by
      have := Real.cosh_pos (ζ / 2)
      positivity
    have := congrArg (fun x => x * (b - a) * (4 * Real.cosh (ζ / 2) ^ 2)) hslope
    field_simp [hba.ne', hpos] at this
    linarith
  calc b - a = 4 * Real.cosh (ζ / 2) ^ 2 * (Real.sigmoid b - Real.sigmoid a) := hfactor
    _ ≤ 4 * Real.cosh (βmax / 2) ^ 2 * ε :=
      mul_le_mul hsq_le h hsig (by positivity)

private theorem abs_sub_le_of_abs_sigmoid_sub_le {z z' βmax ε : ℝ} (hz : |z| ≤ βmax)
    (hz' : |z'| ≤ βmax) (h : |Real.sigmoid z - Real.sigmoid z'| ≤ ε) :
    |z - z'| ≤ 4 * Real.cosh (βmax / 2) ^ 2 * ε := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans h
  rcases lt_trichotomy z z' with hlt | rfl | hlt
  · rw [abs_sub_comm, abs_of_pos (sub_pos.2 hlt)]
    rw [abs_sub_comm] at h
    exact sub_le_of_sigmoid_sub_le hlt hz hz' (le_trans (le_abs_self _) h)
  · simp only [sub_self, abs_zero]
    positivity
  · rw [abs_of_pos (sub_pos.2 hlt)]
    exact sub_le_of_sigmoid_sub_le hlt hz' hz (le_trans (le_abs_self _) h)

private theorem TableSystem.meanThrough_readout_one_nonneg (M : TableSystem ι A) (S : Finset ι)
    (w : ∀ i, A i) (s : ∀ i, A i → A i) :
    0 ≤ M.meanThrough (readout (fun _ => 1) S w) s := by
  simp only [meanThrough, expectation]
  refine sum_nonneg fun x _ => mul_nonneg (M.lawThrough_nonneg s x) ?_
  simp only [readout]
  split_ifs <;> linarith

private theorem TableSystem.meanThrough_readout_one_le_one [Nonempty (∀ i, A i)]
    (M : TableSystem ι A) (S : Finset ι) (w : ∀ i, A i) (s : ∀ i, A i → A i) :
    M.meanThrough (readout (fun _ => 1) S w) s ≤ 1 := by
  have h := M.abs_meanThrough_le (h := readout (fun _ => 1) S w) (V := 1) (fun x => by
    simp only [readout]
    split_ifs <;> norm_num) s
  exact (abs_le.1 h).2

private theorem TableSystem.abs_recordGain_le_mul_recordProb (M : TableSystem ι A)
    {f : (∀ i, A i) → ℝ} {B : ℝ} (hf : ∀ x, |f x| ≤ B) {O : Finset ι} (t : MixedTask A O)
    (w : ∀ i, A i) : |M.recordGain f t w| ≤ B * M.recordProb t w := by
  simp only [recordGain, recordProb, expectation, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
  rw [abs_mul, abs_of_nonneg (t.weight_law.nonneg s), ← mul_assoc, mul_comm B, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (t.weight_law.nonneg s)
  simp only [meanThrough, expectation, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [abs_mul, abs_of_nonneg (M.lawThrough_nonneg s x), ← mul_assoc, mul_comm B, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (M.lawThrough_nonneg s x)
  simp only [readout]
  split_ifs
  · simpa using hf x
  · simp

private theorem TableSystem.abs_recordCondMean_le (M : TableSystem ι A) {f : (∀ i, A i) → ℝ}
    {B : ℝ} (hf : ∀ x, |f x| ≤ B) {O : Finset ι} (t : MixedTask A O) (w : ∀ i, A i)
    (hprob : 0 < M.recordProb t w) : |M.recordCondMean f t w| ≤ B := by
  rw [recordCondMean, abs_div, abs_of_pos hprob, div_le_iff₀ hprob]
  exact M.abs_recordGain_le_mul_recordProb hf t w

private theorem TableSystem.recordGain_const_mul (M : TableSystem ι A) (f : (∀ i, A i) → ℝ)
    (c : ℝ) {O : Finset ι} (t : MixedTask A O) (w : ∀ i, A i) :
    M.recordGain (fun x => c * f x) t w = c * M.recordGain f t w := by
  simp only [recordGain, ← expectation_const_mul]
  refine congrArg _ (funext fun s => ?_)
  simp only [meanThrough, ← expectation_const_mul]
  refine congrArg _ (funext fun x => ?_)
  simp only [readout]
  split_ifs <;> ring

private theorem TableSystem.recordGain_sub (M : TableSystem ι A) (f₁ f₂ : (∀ i, A i) → ℝ)
    {O : Finset ι} (t : MixedTask A O) (w : ∀ i, A i) :
    M.recordGain (fun x => f₁ x - f₂ x) t w = M.recordGain f₁ t w - M.recordGain f₂ t w := by
  simp only [recordGain, ← expectation_sub]
  refine congrArg _ (funext fun s => ?_)
  simp only [meanThrough, ← expectation_sub]
  refine congrArg _ (funext fun x => ?_)
  simp only [readout]
  split_ifs <;> ring

private theorem TableSystem.recordCondMean_const_mul (M : TableSystem ι A) (f : (∀ i, A i) → ℝ)
    (c : ℝ) {O : Finset ι} (t : MixedTask A O) (w : ∀ i, A i) :
    M.recordCondMean (fun x => c * f x) t w = c * M.recordCondMean f t w := by
  rw [recordCondMean, recordCondMean, recordGain_const_mul, mul_div_assoc]

private theorem TableSystem.recordCondMean_sub (M : TableSystem ι A) (f₁ f₂ : (∀ i, A i) → ℝ)
    {O : Finset ι} (t : MixedTask A O) (w : ∀ i, A i) :
    M.recordCondMean (fun x => f₁ x - f₂ x) t w =
      M.recordCondMean f₁ t w - M.recordCondMean f₂ t w := by
  rw [recordCondMean, recordCondMean, recordCondMean, recordGain_sub, sub_div]

private theorem detPureTask_boltzmannAct (M : TableSystem ι A) (g : (∀ i, A i) → ℝ) (β : ℝ)
    (x : ∀ i, A i) (O : Finset ι) :
    M.boltzmannAct g β (detPureTask x O) x = Real.sigmoid (β * g x) := by
  have hprob : M.recordProb (detPureTask x O) x = 1 := by
    simp [recordProb, detPureTask, pureTask, expectation, readout_empty, meanThrough_const]
  have hgain : M.recordGain g (detPureTask x O) x = g x := by
    simp [recordGain, detPureTask, pureTask, expectation, readout_empty, meanThrough_const]
  simp [boltzmannAct, recordCondMean, hprob, hgain]

private theorem halfAnchorTask_recordProb (M : TableSystem ι A) (s : ∀ i, A i → A i)
    {O S : Finset ι} (hS : S ⊆ O) {w z : ∀ i, A i} (hz : Shows S w z) :
    M.recordProb (halfAnchorTask s z hS) w =
      (1 + M.meanThrough (readout (fun _ => 1) S w) s) / 2 := by
  have htwo (F : (∀ i, A i → A i) → ℝ) :
      expectation (halfAnchorTask s z hS : MixedTask A O).weight F =
        (1 / 2 : ℝ) * F s + (1 - 1 / 2 : ℝ) * F (fun i _ => z i) := by
    simp [expectation, halfAnchorTask, add_mul, sum_add_distrib]
  rw [recordProb, htwo, meanThrough_const]
  change (1 / 2 : ℝ) * M.meanThrough (readout (fun _ => 1) S w) s +
    (1 - 1 / 2 : ℝ) * readout (fun _ => 1) S w z = _
  rw [readout, ite_eq_left hz]
  ring

private theorem halfAnchorTask_recordGain (M : TableSystem ι A) (g : (∀ i, A i) → ℝ)
    (s : ∀ i, A i → A i) {O S : Finset ι} (hS : S ⊆ O) {w z : ∀ i, A i} (hz : Shows S w z) :
    M.recordGain g (halfAnchorTask s z hS) w =
      (M.meanThrough (readout g S w) s + g z) / 2 := by
  have htwo (F : (∀ i, A i → A i) → ℝ) :
      expectation (halfAnchorTask s z hS : MixedTask A O).weight F =
        (1 / 2 : ℝ) * F s + (1 - 1 / 2 : ℝ) * F (fun i _ => z i) := by
    simp [expectation, halfAnchorTask, add_mul, sum_add_distrib]
  rw [recordGain, htwo, meanThrough_const]
  change (1 / 2 : ℝ) * M.meanThrough (readout g S w) s +
    (1 - 1 / 2 : ℝ) * readout g S w z = _
  rw [readout, ite_eq_left hz]
  ring

private theorem halfAnchorTask_recordCondMean (M : TableSystem ι A) (g : (∀ i, A i) → ℝ)
    (s : ∀ i, A i → A i) {O S : Finset ι} (hS : S ⊆ O) {w z : ∀ i, A i} (hz : Shows S w z) :
    M.recordCondMean g (halfAnchorTask s z hS) w =
      (M.meanThrough (readout g S w) s + g z) /
        (1 + M.meanThrough (readout (fun _ => 1) S w) s) := by
  rw [recordCondMean, halfAnchorTask_recordGain M g s hS hz, halfAnchorTask_recordProb M s hS hz]
  field_simp

/-! ### Boltzmann policies with no observations -/

/-- **Boltzmann policies with no observations.** With `O = ∅`, pure interventions alone identify
`β * g` and the behavioural equivalence class under `g`, with explicit quantitative stability. -/
theorem softmaxNoObs : SoftmaxNoObs := by
  intro ι _ _ A _ _ g g' M N β β' hβ hβ'
  have hexact : (∀ s, M.boltzmannPureAct g β s = N.boltzmannPureAct g' β' s) ↔
      (∀ x, β' * g' x = β * g x) ∧ Close 0 (readouts g ∅) M N := by
    constructor
    · intro h
      have hlin (s : ∀ i, A i → A i) : β * M.meanThrough g s = β' * N.meanThrough g' s :=
        Real.sigmoid_inj.1 (h s)
      have hpayoff (x : ∀ i, A i) : β' * g' x = β * g x := by
        have hx := hlin (fun i _ => x i)
        rw [meanThrough_const, meanThrough_const] at hx
        exact hx.symm
      refine ⟨hpayoff, ?_⟩
      rintro f ⟨S, hS, w, rfl⟩ s
      obtain rfl : S = ∅ := subset_empty.1 hS
      rw [readout_empty]
      have h1 := hlin s
      have h2 : β' * N.meanThrough g' s = β * N.meanThrough g s := by
        simp only [meanThrough, ← expectation_const_mul]
        refine congrArg _ (funext fun x => hpayoff x)
      have h3 : M.meanThrough g s = N.meanThrough g s :=
        mul_left_cancel₀ hβ.ne' (h1.trans h2)
      rw [h3, sub_self, abs_zero]
    · rintro ⟨hpayoff, hclose⟩ s
      simp only [boltzmannPureAct]
      rcases isEmpty_or_nonempty (∀ i, A i) with hA | hA
      · rw [meanThrough_of_isEmpty, meanThrough_of_isEmpty, mul_zero, mul_zero]
      · obtain ⟨w₀⟩ := hA
        have hmean : M.meanThrough g s = N.meanThrough g s := by
          have := hclose (readout g ∅ w₀) ⟨∅, Subset.rfl, w₀, rfl⟩ s
          rw [readout_empty] at this
          exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
        have hscale : β' * N.meanThrough g' s = β * N.meanThrough g s := by
          simp only [meanThrough, ← expectation_const_mul]
          refine congrArg _ (funext fun x => hpayoff x)
        rw [hscale, ← hmean]
  refine ⟨hexact, ?_, ?_⟩
  · rintro rfl ⟨x, hx⟩ h
    have h1 := (hexact.1 h).1 x
    exact mul_right_cancel₀ hx h1
  · intro βmax ε hβm hβ'm hg hg' hε
    set γ : ℝ := 4 * Real.cosh (βmax / 2) ^ 2 * ε
    have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε fun _ => id)
    have hγ0 : 0 ≤ γ := by positivity
    have hlogit (s : ∀ i, A i → A i) :
        |β * M.meanThrough g s - β' * N.meanThrough g' s| ≤ γ := by
      rcases isEmpty_or_nonempty (∀ i, A i) with hA | hA
      · rw [meanThrough_of_isEmpty, meanThrough_of_isEmpty, mul_zero, mul_zero, sub_self, abs_zero]
        exact hγ0
      · have hb1 : |β * M.meanThrough g s| ≤ βmax := by
          rw [abs_mul, abs_of_pos hβ]
          calc β * |M.meanThrough g s| ≤ β * 1 :=
                mul_le_mul_of_nonneg_left (M.abs_meanThrough_le hg s) hβ.le
            _ ≤ βmax := by linarith
        have hb2 : |β' * N.meanThrough g' s| ≤ βmax := by
          rw [abs_mul, abs_of_pos hβ']
          calc β' * |N.meanThrough g' s| ≤ β' * 1 :=
                mul_le_mul_of_nonneg_left (N.abs_meanThrough_le hg' s) hβ'.le
            _ ≤ βmax := by linarith
        exact abs_sub_le_of_abs_sigmoid_sub_le hb1 hb2 (hε s)
    have hdiv (s : ∀ i, A i → A i) :
        |M.meanThrough g s - (β' / β) * N.meanThrough g' s| ≤ γ / β := by
      have h1 : |β * (M.meanThrough g s - (β' / β) * N.meanThrough g' s)| ≤ γ := by
        have heq : β * (M.meanThrough g s - (β' / β) * N.meanThrough g' s) =
            β * M.meanThrough g s - β' * N.meanThrough g' s := by
          field_simp [hβ.ne']
        rw [heq]
        exact hlogit s
      rw [abs_mul, abs_of_pos hβ] at h1
      exact (le_div_iff₀ hβ).2 (by linarith)
    have hpayoff (x : ∀ i, A i) : |g x - (β' / β) * g' x| ≤ γ / β := by
      simpa [meanThrough_const] using hdiv (fun i _ => x i)
    have hclose : Close (2 * γ / β) (readouts g ∅) M N := by
      rintro f ⟨S, hS, w, rfl⟩ s
      obtain rfl : S = ∅ := subset_empty.1 hS
      rw [readout_empty]
      have : Nonempty (∀ i, A i) := ⟨w⟩
      have h1 := hdiv s
      have h2 : |(β' / β) * N.meanThrough g' s - N.meanThrough g s| ≤ γ / β := by
        have heq : (β' / β) * N.meanThrough g' s - N.meanThrough g s =
            N.meanThrough (fun x => (β' / β) * g' x - g x) s := by
          simp only [meanThrough, ← expectation_const_mul, ← expectation_sub]
        rw [heq]
        exact N.abs_meanThrough_le (fun x => by rw [abs_sub_comm]; exact hpayoff x) s
      calc |M.meanThrough g s - N.meanThrough g s|
          ≤ |M.meanThrough g s - (β' / β) * N.meanThrough g' s| +
              |(β' / β) * N.meanThrough g' s - N.meanThrough g s| := abs_sub_le _ _ _
        _ ≤ γ / β + γ / β := add_le_add h1 h2
        _ = 2 * γ / β := by ring
    refine ⟨hpayoff, hclose, tableRecovery_of_close hclose, ?_⟩
    intro hg_eq hβ_eq
    have hclose1 : Close (γ / β) (readouts g ∅) M N := by
      rintro f ⟨S, hS, w, rfl⟩ s
      obtain rfl : S = ∅ := subset_empty.1 hS
      rw [readout_empty]
      have h1 := hdiv s
      rw [hg_eq, hβ_eq, div_self hβ.ne', one_mul] at h1
      exact h1
    exact ⟨hclose1, tableRecovery_of_close hclose1⟩

/-! ### Counterexample: pure interventions fail when `O ≠ ∅` -/

private def indBinModel (p q : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    TableSystem (Fin 2) (fun _ => Bool) where
  row i _ b := if i = 0 then (if b then p else 1 - p) else (if b then q else 1 - q)
  row_law i _ := by
    refine ⟨fun b => ?_, ?_⟩
    · fin_cases i <;> cases b <;> simp <;> linarith [hp.1, hp.2, hq.1, hq.2]
    · fin_cases i <;> simp
  acyclic := ⟨fun _ => ∅, ⟨fun _ => 0, fun _ _ h => (notMem_empty _ h).elim⟩, fun _ _ _ _ => rfl⟩

/-- **Pure interventions fail with observations.** Two independent binary models with different
tables for the observed variable have identical Boltzmann policies on every pure intervention, yet
different behaviours on `readouts g O`. -/
theorem softmaxPureFailsWithObs : SoftmaxPureFailsWithObs := by
  let O : Finset (Fin 2) := {0}
  let g : (Fin 2 → Bool) → ℝ := fun x => if x 1 then 1 else -1
  let M := indBinModel (1 / 4) (3 / 4) (by norm_num) (by norm_num)
  let N := indBinModel (3 / 4) (3 / 4) (by norm_num) (by norm_num)
  refine ⟨M, N, ?_, ?_, ?_⟩
  · intro h
    have := congrFun (congrFun h (fun _ => true)) true
    simp [M, N, indBinModel] at this
    norm_num at this
  · intro β S hS s w
    have hpush_pos (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (f : Bool → Bool) (b : Bool) :
        0 < pushMass f (fun a => if a then p else 1 - p) b ↔ f true = b ∨ f false = b := by
      simp only [pushMass, Fintype.sum_bool]
      cases h1 : f true == b <;> cases h2 : f false == b <;>
        simp_all
    have hpush_sum (p : ℝ) (f : Bool → Bool) :
        pushMass f (fun a => if a then p else 1 - p) true +
          pushMass f (fun a => if a then p else 1 - p) false = 1 := by
      simp only [pushMass, Fintype.sum_bool]
      cases f true <;> cases f false <;> norm_num
    let pM (b : Bool) : ℝ := pushMass (s 0) (fun a => if a then (1 / 4 : ℝ) else 1 - 1 / 4) b
    let pN (b : Bool) : ℝ := pushMass (s 0) (fun a => if a then (3 / 4 : ℝ) else 1 - 3 / 4) b
    let q (b : Bool) : ℝ := pushMass (s 1) (fun a => if a then (3 / 4 : ℝ) else 1 - 3 / 4) b
    have hlawM (x : Fin 2 → Bool) : M.lawThrough s x = pM (x 0) * q (x 1) := by
      simp [lawThrough, Fin.prod_univ_two, M, indBinModel, pM, q]
    have hlawN (x : Fin 2 → Bool) : N.lawThrough s x = pN (x 0) * q (x 1) := by
      simp [lawThrough, Fin.prod_univ_two, N, indBinModel, pN, q]
    have hpM_sum : pM true + pM false = 1 := hpush_sum (1 / 4) (s 0)
    have hpN_sum : pN true + pN false = 1 := hpush_sum (3 / 4) (s 0)
    have hq_sum : q true + q false = 1 := hpush_sum (3 / 4) (s 1)
    have hp_iff (b : Bool) : 0 < pM b ↔ 0 < pN b :=
      (hpush_pos (1 / 4) (by norm_num) (by norm_num) (s 0) b).trans
        (hpush_pos (3 / 4) (by norm_num) (by norm_num) (s 0) b).symm
    have hsum_pair (F : Bool → Bool → ℝ) :
        ∑ x : Fin 2 → Bool, F (x 0) (x 1) =
          F true true + F true false + F false true + F false false := by
      let e : (Fin 2 → Bool) ≃ Bool × Bool :=
        { toFun := fun x => (x 0, x 1)
          invFun := fun p i => if i = 0 then p.1 else p.2
          left_inv := fun x => funext fun i => by fin_cases i <;> rfl
          right_inv := fun p => by cases p; rfl }
      rw [← Equiv.sum_comp e.symm]
      simp [e, Fintype.sum_prod_type]
      ring
    have hmean_prod (K : TableSystem (Fin 2) (fun _ => Bool)) (p : Bool → ℝ)
        (hlaw : ∀ x, K.lawThrough s x = p (x 0) * q (x 1)) (F : Bool → Bool → ℝ) :
        K.meanThrough (fun x => F (x 0) (x 1)) s =
          p true * q true * F true true + p true * q false * F true false +
            p false * q true * F false true + p false * q false * F false false := by
      simp only [meanThrough, expectation, hlaw]
      exact hsum_pair fun a b => p a * q b * F a b
    have hS_cases : S = ∅ ∨ S = {0} := subset_singleton_iff.1 hS
    rcases hS_cases with rfl | rfl
    · have hprobM : M.recordProb (pureTask s hS) w = 1 := by
        simp only [recordProb, pureTask, expectation, ite_mul, one_mul, zero_mul, sum_ite_eq',
          mem_univ, ↓reduceIte, readout_empty]
        have := hmean_prod M pM hlawM (fun _ _ => 1)
        simp only [mul_one] at this
        rw [this]
        nlinarith [hpM_sum, hq_sum]
      have hprobN : N.recordProb (pureTask s hS) w = 1 := by
        simp only [recordProb, pureTask, expectation, ite_mul, one_mul, zero_mul, sum_ite_eq',
          mem_univ, ↓reduceIte, readout_empty]
        have := hmean_prod N pN hlawN (fun _ _ => 1)
        simp only [mul_one] at this
        rw [this]
        nlinarith [hpN_sum, hq_sum]
      have hgainM : M.recordGain g (pureTask s hS) w = q true - q false := by
        simp only [recordGain, pureTask, expectation, ite_mul, one_mul, zero_mul, sum_ite_eq',
          mem_univ, ↓reduceIte, readout_empty]
        have h1 := hmean_prod M pM hlawM (fun _ b => if b then 1 else -1)
        simp only [↓reduceIte, Bool.false_eq_true, mul_one, mul_neg] at h1
        change M.meanThrough (fun x => if x 1 = true then (1 : ℝ) else -1) s = q true - q false
        rw [h1]
        linear_combination (q true - q false) * hpM_sum
      have hgainN : N.recordGain g (pureTask s hS) w = q true - q false := by
        simp only [recordGain, pureTask, expectation, ite_mul, one_mul, zero_mul, sum_ite_eq',
          mem_univ, ↓reduceIte, readout_empty]
        have h1 := hmean_prod N pN hlawN (fun _ b => if b then 1 else -1)
        simp only [↓reduceIte, Bool.false_eq_true, mul_one, mul_neg] at h1
        change N.meanThrough (fun x => if x 1 = true then (1 : ℝ) else -1) s = q true - q false
        rw [h1]
        linear_combination (q true - q false) * hpN_sum
      refine ⟨by rw [hprobM, hprobN], ?_⟩
      show Real.sigmoid (β * (M.recordGain g (pureTask s hS) w / M.recordProb (pureTask s hS) w)) =
        Real.sigmoid (β * (N.recordGain g (pureTask s hS) w / N.recordProb (pureTask s hS) w))
      rw [hprobM, hprobN, hgainM, hgainN]
    · have hprobM : M.recordProb (pureTask s hS) w = pM (w 0) := by
        simp only [recordProb, pureTask, expectation, ite_mul, one_mul, zero_mul, sum_ite_eq',
          mem_univ, ↓reduceIte]
        have hfn : readout (fun _ => 1) ({0} : Finset (Fin 2)) w =
            fun x => if x 0 = w 0 then (1 : ℝ) else 0 := by
          funext x; simp [readout, Shows]
        rw [hfn, hmean_prod M pM hlawM (fun a _ => if a = w 0 then 1 else 0)]
        cases w 0 <;> simp <;> linear_combination pM _ * hq_sum
      have hprobN : N.recordProb (pureTask s hS) w = pN (w 0) := by
        simp only [recordProb, pureTask, expectation, ite_mul, one_mul, zero_mul, sum_ite_eq',
          mem_univ, ↓reduceIte]
        have hfn : readout (fun _ => 1) ({0} : Finset (Fin 2)) w =
            fun x => if x 0 = w 0 then (1 : ℝ) else 0 := by
          funext x; simp [readout, Shows]
        rw [hfn, hmean_prod N pN hlawN (fun a _ => if a = w 0 then 1 else 0)]
        cases w 0 <;> simp <;> linear_combination pN _ * hq_sum
      have hgainM : M.recordGain g (pureTask s hS) w = pM (w 0) * (q true - q false) := by
        simp only [recordGain, pureTask, expectation, ite_mul, one_mul, zero_mul, sum_ite_eq',
          mem_univ, ↓reduceIte]
        have hfn : readout g ({0} : Finset (Fin 2)) w =
            fun x => if x 0 = w 0 then (if x 1 then (1 : ℝ) else -1) else 0 := by
          funext x; simp [readout, Shows, g]
        rw [hfn, hmean_prod M pM hlawM (fun a b => if a = w 0 then (if b then 1 else -1) else 0)]
        cases w 0 <;> simp <;> ring
      have hgainN : N.recordGain g (pureTask s hS) w = pN (w 0) * (q true - q false) := by
        simp only [recordGain, pureTask, expectation, ite_mul, one_mul, zero_mul, sum_ite_eq',
          mem_univ, ↓reduceIte]
        have hfn : readout g ({0} : Finset (Fin 2)) w =
            fun x => if x 0 = w 0 then (if x 1 then (1 : ℝ) else -1) else 0 := by
          funext x; simp [readout, Shows, g]
        rw [hfn, hmean_prod N pN hlawN (fun a b => if a = w 0 then (if b then 1 else -1) else 0)]
        cases w 0 <;> simp <;> ring
      refine ⟨by rw [hprobM, hprobN]; exact hp_iff (w 0), ?_⟩
      show Real.sigmoid (β * (M.recordGain g (pureTask s hS) w / M.recordProb (pureTask s hS) w)) =
        Real.sigmoid (β * (N.recordGain g (pureTask s hS) w / N.recordProb (pureTask s hS) w))
      rw [hprobM, hprobN, hgainM, hgainN]
      have hnonnegM : 0 ≤ pM (w 0) :=
        pushMass_nonneg _ (fun a => by cases a <;> norm_num) _
      have hnonnegN : 0 ≤ pN (w 0) :=
        pushMass_nonneg _ (fun a => by cases a <;> norm_num) _
      rcases eq_or_lt_of_le hnonnegM with h0 | hposM
      · have h0N : pN (w 0) = 0 := by
          rcases eq_or_lt_of_le hnonnegN with h0' | hposN
          · exact h0'.symm
          · exfalso
            have := (hp_iff (w 0)).2 hposN
            linarith
        rw [← h0, h0N]
      · have hposN : 0 < pN (w 0) := (hp_iff (w 0)).1 hposM
        rw [mul_div_cancel_left₀ _ hposM.ne', mul_div_cancel_left₀ _ hposN.ne']
  · intro hclose
    have hmem : readout g O (fun _ => true) ∈ readouts g O := ⟨O, Subset.rfl, fun _ => true, rfl⟩
    have h0 := hclose _ hmem (fun _ => id)
    have hsum_pair (F : Bool → Bool → ℝ) :
        ∑ x : Fin 2 → Bool, F (x 0) (x 1) =
          F true true + F true false + F false true + F false false := by
      let e : (Fin 2 → Bool) ≃ Bool × Bool :=
        { toFun := fun x => (x 0, x 1)
          invFun := fun p i => if i = 0 then p.1 else p.2
          left_inv := fun x => funext fun i => by fin_cases i <;> rfl
          right_inv := fun p => by cases p; rfl }
      rw [← Equiv.sum_comp e.symm]
      simp [e, Fintype.sum_prod_type]
      ring
    have hMval : M.meanThrough (readout g O (fun _ => true)) (fun _ => id) = 1 / 8 := by
      have hlaw (x : Fin 2 → Bool) :
          M.lawThrough (fun _ => id) x * readout g O (fun _ => true) x =
            (if x 0 then (1 / 4 : ℝ) else 1 - 1 / 4) *
              (if x 1 then (3 / 4 : ℝ) else 1 - 3 / 4) *
              (if x 0 = true then (if x 1 then 1 else -1) else 0) := by
        simp [lawThrough, Fin.prod_univ_two, pushMass_id, M, indBinModel, readout, Shows, O, g]
      simp only [meanThrough, expectation, hlaw]
      rw [hsum_pair fun a b => (if a then (1 / 4 : ℝ) else 1 - 1 / 4) *
        (if b then (3 / 4 : ℝ) else 1 - 3 / 4) * (if a = true then (if b then 1 else -1) else 0)]
      norm_num
    have hNval : N.meanThrough (readout g O (fun _ => true)) (fun _ => id) = 3 / 8 := by
      have hlaw (x : Fin 2 → Bool) :
          N.lawThrough (fun _ => id) x * readout g O (fun _ => true) x =
            (if x 0 then (3 / 4 : ℝ) else 1 - 3 / 4) *
              (if x 1 then (3 / 4 : ℝ) else 1 - 3 / 4) *
              (if x 0 = true then (if x 1 then 1 else -1) else 0) := by
        simp [lawThrough, Fin.prod_univ_two, pushMass_id, N, indBinModel, readout, Shows, O, g]
      simp only [meanThrough, expectation, hlaw]
      rw [hsum_pair fun a b => (if a then (3 / 4 : ℝ) else 1 - 3 / 4) *
        (if b then (3 / 4 : ℝ) else 1 - 3 / 4) * (if a = true then (if b then 1 else -1) else 0)]
      norm_num
    rw [hMval, hNval] at h0
    norm_num at h0

/-! ### Boltzmann policies with observations via two 50/50 anchor mixtures -/

private theorem two_anchor_algebra {p p' ξ ξ' a₁ a₂ q₁ q₂ q₁' q₂' Δ τ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1)
    (hΔ : 0 < Δ) (ha : Δ ≤ a₁ - a₂)
    (hq₁ : q₁ = (ξ + a₁) / (1 + p)) (hq₂ : q₂ = (ξ + a₂) / (1 + p))
    (hq₁' : q₁' = (ξ' + a₁) / (1 + p')) (hq₂' : q₂' = (ξ' + a₂) / (1 + p'))
    (hb₁ : |q₁| ≤ 1) (hb₂ : |q₂| ≤ 1)
    (hd₁ : |q₁ - q₁'| ≤ τ) (hd₂ : |q₂ - q₂'| ≤ τ) :
    |p - p'| ≤ 8 * τ / Δ ∧ |ξ - ξ'| ≤ 8 * τ / Δ := by
  have hp_pos : 0 < 1 + p := by linarith
  have hp'_pos : 0 < 1 + p' := by linarith
  have ha_pos : 0 < a₁ - a₂ := hΔ.trans_le ha
  have h1 : (1 + p) * q₁ = ξ + a₁ := by rw [hq₁]; field_simp [hp_pos.ne']
  have h2 : (1 + p) * q₂ = ξ + a₂ := by rw [hq₂]; field_simp [hp_pos.ne']
  have h1' : (1 + p') * q₁' = ξ' + a₁ := by rw [hq₁']; field_simp [hp'_pos.ne']
  have h2' : (1 + p') * q₂' = ξ' + a₂ := by rw [hq₂']; field_simp [hp'_pos.ne']
  have hsub : (1 + p) * (q₁ - q₂) = a₁ - a₂ := by linarith
  have hsub' : (1 + p') * (q₁' - q₂') = a₁ - a₂ := by linarith
  have hprod_le : (1 + p) * (1 + p') ≤ 4 := by nlinarith
  have hprod_nonneg : 0 ≤ (1 + p) * (1 + p') := by positivity
  have hτ0 : 0 ≤ τ := (abs_nonneg _).trans hd₁
  have hpid : (a₁ - a₂) * (p' - p) = (1 + p) * (1 + p') * ((q₁ - q₁') - (q₂ - q₂')) := by
    have hA : (a₁ - a₂) * (1 + p') = (1 + p) * (q₁ - q₂) * (1 + p') := by rw [hsub]
    have hB : (a₁ - a₂) * (1 + p) = (1 + p') * (q₁' - q₂') * (1 + p) := by rw [hsub']
    linarith
  have hξid : (a₁ - a₂) * (ξ - ξ') =
      (1 + p) * (1 + p') * (q₁ * (q₂ - q₂') - q₂ * (q₁ - q₁')) := by
    have hξ : ξ - ξ' = (1 + p) * q₁ - (1 + p') * q₁' := by linarith
    have hA : (1 + p) * q₁ * (a₁ - a₂) = (1 + p) * q₁ * ((1 + p') * (q₁' - q₂')) := by rw [hsub']
    have hB : (1 + p') * q₁' * (a₁ - a₂) = (1 + p') * q₁' * ((1 + p) * (q₁ - q₂)) := by rw [hsub]
    calc (a₁ - a₂) * (ξ - ξ')
        = (1 + p) * q₁ * (a₁ - a₂) - (1 + p') * q₁' * (a₁ - a₂) := by rw [hξ]; ring
      _ = (1 + p) * q₁ * ((1 + p') * (q₁' - q₂')) -
            (1 + p') * q₁' * ((1 + p) * (q₁ - q₂)) := by rw [hA, hB]
      _ = (1 + p) * (1 + p') * (q₁ * (q₂ - q₂') - q₂ * (q₁ - q₁')) := by ring
  have hdiv_le : (1 + p) * (1 + p') / (a₁ - a₂) ≤ 4 / Δ := by
    calc (1 + p) * (1 + p') / (a₁ - a₂) ≤ 4 / (a₁ - a₂) :=
          div_le_div_of_nonneg_right hprod_le ha_pos.le
      _ ≤ 4 / Δ := div_le_div_of_nonneg_left (by norm_num) hΔ ha
  constructor
  · rw [abs_sub_comm]
    have hpeq : p' - p = ((1 + p) * (1 + p') / (a₁ - a₂)) * ((q₁ - q₁') - (q₂ - q₂')) := by
      rw [div_mul_eq_mul_div, ← hpid, mul_div_cancel_left₀ _ ha_pos.ne']
    rw [hpeq, abs_mul, abs_of_nonneg (div_nonneg hprod_nonneg ha_pos.le)]
    have htri : |(q₁ - q₁') - (q₂ - q₂')| ≤ 2 * τ := by
      calc |(q₁ - q₁') - (q₂ - q₂')| ≤ |q₁ - q₁'| + |q₂ - q₂'| := abs_sub _ _
        _ ≤ τ + τ := add_le_add hd₁ hd₂
        _ = 2 * τ := by ring
    calc ((1 + p) * (1 + p') / (a₁ - a₂)) * |(q₁ - q₁') - (q₂ - q₂')|
        ≤ (4 / Δ) * (2 * τ) := mul_le_mul hdiv_le htri (abs_nonneg _) (by positivity)
      _ = 8 * τ / Δ := by ring
  · have hξeq : ξ - ξ' =
        ((1 + p) * (1 + p') / (a₁ - a₂)) * (q₁ * (q₂ - q₂') - q₂ * (q₁ - q₁')) := by
      rw [div_mul_eq_mul_div, ← hξid, mul_div_cancel_left₀ _ ha_pos.ne']
    rw [hξeq, abs_mul, abs_of_nonneg (div_nonneg hprod_nonneg ha_pos.le)]
    have htri : |q₁ * (q₂ - q₂') - q₂ * (q₁ - q₁')| ≤ 2 * τ := by
      calc |q₁ * (q₂ - q₂') - q₂ * (q₁ - q₁')|
          ≤ |q₁ * (q₂ - q₂')| + |q₂ * (q₁ - q₁')| := abs_sub _ _
        _ = |q₁| * |q₂ - q₂'| + |q₂| * |q₁ - q₁'| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * τ + 1 * τ := add_le_add
              (mul_le_mul hb₁ hd₂ (abs_nonneg _) zero_le_one)
              (mul_le_mul hb₂ hd₁ (abs_nonneg _) zero_le_one)
        _ = 2 * τ := by ring
    calc ((1 + p) * (1 + p') / (a₁ - a₂)) * |q₁ * (q₂ - q₂') - q₂ * (q₁ - q₁')|
        ≤ (4 / Δ) * (2 * τ) := mul_le_mul hdiv_le htri (abs_nonneg _) (by positivity)
      _ = 8 * τ / Δ := by ring

private theorem close_readouts_of_close_readoutsPlus {g : (∀ i, A i) → ℝ} {O : Finset ι}
    {M N : TableSystem ι A} {η : ℝ} (h : Close η (readoutsPlus g O) M N) :
    Close η (readouts g O) M N :=
  fun f hf s => h f (.inl hf) s

/-- **Boltzmann policies with observations via two 50/50 anchor mixtures.** Under an anchor spread
`Δ > 0`, deterministic pure tasks and two 50/50 anchor mixtures per `(s, S ⊆ O, w)` recover `β * g`
and the augmented read-out family `readoutsPlus g O`, both exactly and quantitatively. -/
theorem softmaxTwoAnchors : SoftmaxTwoAnchors := by
  intro ι _ _ A _ _ g g' O M N β β' Δ z₁ z₂ hβ hβ' hΔ hanch
  have hconverse : ((∀ x, β' * g' x = β * g x) ∧ Close 0 (readoutsPlus g O) M N) →
      Close 0 (readouts g O) M N ∧
        ∀ (t : MixedTask A O) (w : ∀ i, A i),
          M.recordProb t w = N.recordProb t w ∧
            M.boltzmannAct g β t w = N.boltzmannAct g' β' t w := by
    rintro ⟨hpayoff, hclose⟩
    refine ⟨close_readouts_of_close_readoutsPlus hclose, fun t w => ?_⟩
    have hprob : M.recordProb t w = N.recordProb t w := by
      simp only [recordProb]
      refine congrArg _ (funext fun s => ?_)
      have h0 := hclose (readout (fun _ => 1) t.shown w)
        (.inr ⟨t.shown, t.shown_subset, w, rfl⟩) s
      exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)
    have hgain : β * M.recordGain g t w = β' * N.recordGain g' t w := by
      have h1 : M.recordGain g t w = N.recordGain g t w := by
        simp only [recordGain]
        refine congrArg _ (funext fun s => ?_)
        have h0 := hclose (readout g t.shown w) (.inl ⟨t.shown, t.shown_subset, w, rfl⟩) s
        exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)
      rw [h1, ← N.recordGain_const_mul g β t w, ← N.recordGain_const_mul g' β' t w]
      have hfn : (fun x => β' * g' x) = fun x => β * g x := funext hpayoff
      rw [hfn]
    refine ⟨hprob, ?_⟩
    simp only [boltzmannAct, recordCondMean, ← mul_div_assoc, hprob, hgain]
  have hexact : ((∀ x, M.boltzmannAct g β (detPureTask x O) x =
        N.boltzmannAct g' β' (detPureTask x O) x) ∧
      ∀ (S : Finset ι) (hS : S ⊆ O) (s : ∀ i, A i → A i) (w : ∀ i, A i),
        M.boltzmannAct g β (halfAnchorTask s (z₁ w) hS) w =
          N.boltzmannAct g' β' (halfAnchorTask s (z₁ w) hS) w ∧
        M.boltzmannAct g β (halfAnchorTask s (z₂ w) hS) w =
          N.boltzmannAct g' β' (halfAnchorTask s (z₂ w) hS) w) ↔
      (∀ x, β' * g' x = β * g x) ∧ Close 0 (readoutsPlus g O) M N := by
    constructor
    · rintro ⟨hdet, hhalf⟩
      have hpayoff (x : ∀ i, A i) : β' * g' x = β * g x := by
        have hx := hdet x
        rw [detPureTask_boltzmannAct, detPureTask_boltzmannAct, Real.sigmoid_inj] at hx
        exact hx.symm
      have hpair (S : Finset ι) (hS : S ⊆ O) (s : ∀ i, A i → A i) (w : ∀ i, A i) :
          M.meanThrough (readout (fun _ => 1) S w) s =
              N.meanThrough (readout (fun _ => 1) S w) s ∧
            M.meanThrough (readout g S w) s = N.meanThrough (readout g S w) s := by
        obtain ⟨hz₁, hz₂, hspread⟩ := hanch w
        have hz₁S : Shows S w (z₁ w) := fun i hi => hz₁ i (hS hi)
        have hz₂S : Shows S w (z₂ w) := fun i hi => hz₂ i (hS hi)
        obtain ⟨hT₁, hT₂⟩ := hhalf S hS s w
        have hq (z : ∀ i, A i) (hz : Shows S w z)
            (hT : M.boltzmannAct g β (halfAnchorTask s z hS) w =
              N.boltzmannAct g' β' (halfAnchorTask s z hS) w) :
            M.recordCondMean g (halfAnchorTask s z hS) w =
              N.recordCondMean g (halfAnchorTask s z hS) w := by
          have h1 := Real.sigmoid_inj.1 hT
          have h2 : β' * N.recordCondMean g' (halfAnchorTask s z hS) w =
              β * N.recordCondMean g (halfAnchorTask s z hS) w := by
            rw [← N.recordCondMean_const_mul g' β', ← N.recordCondMean_const_mul g β]
            have hfn : (fun x => β' * g' x) = fun x => β * g x := funext hpayoff
            rw [hfn]
          exact mul_left_cancel₀ hβ.ne' (h1.trans h2)
        have hq₁ := hq (z₁ w) hz₁S hT₁
        have hq₂ := hq (z₂ w) hz₂S hT₂
        rw [halfAnchorTask_recordCondMean M g s hS hz₁S,
          halfAnchorTask_recordCondMean N g s hS hz₁S] at hq₁
        rw [halfAnchorTask_recordCondMean M g s hS hz₂S,
          halfAnchorTask_recordCondMean N g s hS hz₂S] at hq₂
        set p := M.meanThrough (readout (fun _ => 1) S w) s
        set p' := N.meanThrough (readout (fun _ => 1) S w) s
        set ξ := M.meanThrough (readout g S w) s
        set ξ' := N.meanThrough (readout g S w) s
        have hp_pos : 0 < 1 + p := by linarith [M.meanThrough_readout_one_nonneg S w s]
        have hp'_pos : 0 < 1 + p' := by linarith [N.meanThrough_readout_one_nonneg S w s]
        have ha_pos : 0 < g (z₁ w) - g (z₂ w) := hΔ.trans_le hspread
        have hdiff_eq : (g (z₁ w) - g (z₂ w)) / (1 + p) = (g (z₁ w) - g (z₂ w)) / (1 + p') := by
          have hL : (ξ + g (z₁ w)) / (1 + p) - (ξ + g (z₂ w)) / (1 + p) =
              (g (z₁ w) - g (z₂ w)) / (1 + p) := by ring
          have hR : (ξ' + g (z₁ w)) / (1 + p') - (ξ' + g (z₂ w)) / (1 + p') =
              (g (z₁ w) - g (z₂ w)) / (1 + p') := by ring
          linarith
        have hp_eq : p = p' := by
          field_simp [hp_pos.ne', hp'_pos.ne'] at hdiff_eq
          nlinarith
        rw [hp_eq] at hq₁
        have hξ_eq : ξ = ξ' := by
          field_simp [hp'_pos.ne'] at hq₁
          linarith
        exact ⟨hp_eq, hξ_eq⟩
      refine ⟨hpayoff, ?_⟩
      rintro f (⟨S, hS, w, rfl⟩ | ⟨S, hS, w, rfl⟩) s
      · rw [(hpair S hS s w).2, sub_self, abs_zero]
      · rw [(hpair S hS s w).1, sub_self, abs_zero]
    · intro h
      have hact := (hconverse h).2
      exact ⟨fun x => (hact (detPureTask x O) x).2,
        fun S hS s w => ⟨(hact (halfAnchorTask s (z₁ w) hS) w).2,
          (hact (halfAnchorTask s (z₂ w) hS) w).2⟩⟩
  refine ⟨hexact, hconverse, ?_⟩
  intro βmax ε hβm hβ'm hg hg'
  set γ : ℝ := 4 * Real.cosh (βmax / 2) ^ 2 * ε
  have hquant_core (c : ℝ) (hc : c = β' / β) (τ : ℝ)
      (hpayoff : ∀ x, |g x - c * g' x| ≤ τ - γ / β)
      (hhalf : ∀ (S : Finset ι) (hS : S ⊆ O) (s : ∀ i, A i → A i) (w : ∀ i, A i),
        |M.boltzmannAct g β (halfAnchorTask s (z₁ w) hS) w -
          N.boltzmannAct g' β' (halfAnchorTask s (z₁ w) hS) w| ≤ ε ∧
        |M.boltzmannAct g β (halfAnchorTask s (z₂ w) hS) w -
          N.boltzmannAct g' β' (halfAnchorTask s (z₂ w) hS) w| ≤ ε) :
      Close (8 * τ / Δ) (readoutsPlus g O) M N := by
    have hstep (S : Finset ι) (hS : S ⊆ O) (s : ∀ i, A i → A i) (w : ∀ i, A i) :
        |M.meanThrough (readout (fun _ => 1) S w) s -
            N.meanThrough (readout (fun _ => 1) S w) s| ≤ 8 * τ / Δ ∧
          |M.meanThrough (readout g S w) s - N.meanThrough (readout g S w) s| ≤ 8 * τ / Δ := by
      have hA : Nonempty (∀ i, A i) := ⟨w⟩
      obtain ⟨hz₁, hz₂, hspread⟩ := hanch w
      have hz₁S : Shows S w (z₁ w) := fun i hi => hz₁ i (hS hi)
      have hz₂S : Shows S w (z₂ w) := fun i hi => hz₂ i (hS hi)
      obtain ⟨hT₁, hT₂⟩ := hhalf S hS s w
      have hq_diff (z : ∀ i, A i) (hz : Shows S w z)
          (hT : |M.boltzmannAct g β (halfAnchorTask s z hS) w -
            N.boltzmannAct g' β' (halfAnchorTask s z hS) w| ≤ ε) :
          |M.recordCondMean g (halfAnchorTask s z hS) w -
            N.recordCondMean g (halfAnchorTask s z hS) w| ≤ τ := by
        let T := halfAnchorTask s z hS
        have hprobM : 0 < M.recordProb T w := by
          rw [halfAnchorTask_recordProb M s hS hz]
          linarith [M.meanThrough_readout_one_nonneg S w s]
        have hprobN : 0 < N.recordProb T w := by
          rw [halfAnchorTask_recordProb N s hS hz]
          linarith [N.meanThrough_readout_one_nonneg S w s]
        have hbM : |β * M.recordCondMean g T w| ≤ βmax := by
          rw [abs_mul, abs_of_pos hβ]
          calc β * |M.recordCondMean g T w| ≤ β * 1 :=
                mul_le_mul_of_nonneg_left (M.abs_recordCondMean_le hg T w hprobM) hβ.le
            _ ≤ βmax := by linarith
        have hbN : |β' * N.recordCondMean g' T w| ≤ βmax := by
          rw [abs_mul, abs_of_pos hβ']
          calc β' * |N.recordCondMean g' T w| ≤ β' * 1 :=
                mul_le_mul_of_nonneg_left (N.abs_recordCondMean_le hg' T w hprobN) hβ'.le
            _ ≤ βmax := by linarith
        have hlogit := abs_sub_le_of_abs_sigmoid_sub_le hbM hbN hT
        have h1 : |M.recordCondMean g T w - N.recordCondMean (fun x => c * g' x) T w| ≤ γ / β := by
          have hmul : |β * (M.recordCondMean g T w - N.recordCondMean (fun x => c * g' x) T w)| ≤
              γ := by
            have heq : β * (M.recordCondMean g T w - N.recordCondMean (fun x => c * g' x) T w) =
                β * M.recordCondMean g T w - β' * N.recordCondMean g' T w := by
              rw [N.recordCondMean_const_mul, hc]
              field_simp [hβ.ne']
            rw [heq]
            exact hlogit
          rw [abs_mul, abs_of_pos hβ] at hmul
          exact (le_div_iff₀ hβ).2 (by linarith)
        have h2 : |N.recordCondMean (fun x => c * g' x) T w - N.recordCondMean g T w| ≤
            τ - γ / β := by
          rw [← N.recordCondMean_sub]
          exact N.abs_recordCondMean_le
            (fun x => by rw [abs_sub_comm]; exact hpayoff x) T w hprobN
        calc |M.recordCondMean g T w - N.recordCondMean g T w|
            ≤ |M.recordCondMean g T w - N.recordCondMean (fun x => c * g' x) T w| +
                |N.recordCondMean (fun x => c * g' x) T w - N.recordCondMean g T w| :=
              abs_sub_le _ _ _
          _ ≤ γ / β + (τ - γ / β) := add_le_add h1 h2
          _ = τ := by ring
      have hprob1 : 0 < M.recordProb (halfAnchorTask s (z₁ w) hS) w := by
        rw [halfAnchorTask_recordProb M s hS hz₁S]
        linarith [M.meanThrough_readout_one_nonneg S w s]
      have hprob2 : 0 < M.recordProb (halfAnchorTask s (z₂ w) hS) w := by
        rw [halfAnchorTask_recordProb M s hS hz₂S]
        linarith [M.meanThrough_readout_one_nonneg S w s]
      exact two_anchor_algebra
        (M.meanThrough_readout_one_nonneg S w s) (M.meanThrough_readout_one_le_one S w s)
        (N.meanThrough_readout_one_nonneg S w s) (N.meanThrough_readout_one_le_one S w s)
        hΔ hspread
        (halfAnchorTask_recordCondMean M g s hS hz₁S)
        (halfAnchorTask_recordCondMean M g s hS hz₂S)
        (halfAnchorTask_recordCondMean N g s hS hz₁S)
        (halfAnchorTask_recordCondMean N g s hS hz₂S)
        (M.abs_recordCondMean_le hg _ w hprob1)
        (M.abs_recordCondMean_le hg _ w hprob2)
        (hq_diff (z₁ w) hz₁S hT₁) (hq_diff (z₂ w) hz₂S hT₂)
    rintro f (⟨S, hS, w, rfl⟩ | ⟨S, hS, w, rfl⟩) s
    · exact (hstep S hS s w).2
    · exact (hstep S hS s w).1
  constructor
  · rintro ⟨hdet, hhalf⟩
    have hpayoff (x : ∀ i, A i) : |g x - (β' / β) * g' x| ≤ γ / β := by
      have hx := hdet x
      rw [detPureTask_boltzmannAct, detPureTask_boltzmannAct] at hx
      have hb1 : |β * g x| ≤ βmax := by
        rw [abs_mul, abs_of_pos hβ]
        calc β * |g x| ≤ β * 1 := mul_le_mul_of_nonneg_left (hg x) hβ.le
          _ ≤ βmax := by linarith
      have hb2 : |β' * g' x| ≤ βmax := by
        rw [abs_mul, abs_of_pos hβ']
        calc β' * |g' x| ≤ β' * 1 := mul_le_mul_of_nonneg_left (hg' x) hβ'.le
          _ ≤ βmax := by linarith
      have hlogit := abs_sub_le_of_abs_sigmoid_sub_le hb1 hb2 hx
      have hmul : |β * (g x - (β' / β) * g' x)| ≤ γ := by
        have heq : β * (g x - (β' / β) * g' x) = β * g x - β' * g' x := by field_simp [hβ.ne']
        rw [heq]
        exact hlogit
      rw [abs_mul, abs_of_pos hβ] at hmul
      exact (le_div_iff₀ hβ).2 (by linarith)
    have hclosePlus : Close (16 * γ / (Δ * β)) (readoutsPlus g O) M N := by
      have h1 := hquant_core (β' / β) rfl (2 * γ / β)
        (fun x => by simpa [show 2 * γ / β - γ / β = γ / β by ring] using hpayoff x) hhalf
      have heq : 8 * (2 * γ / β) / Δ = 16 * γ / (Δ * β) := by ring
      rwa [heq] at h1
    exact ⟨hpayoff, hclosePlus, close_readouts_of_close_readoutsPlus hclosePlus,
      tableRecovery_of_close hclosePlus⟩
  · intro hg_eq hβ_eq hhalf
    have hclosePlus : Close (8 * γ / (Δ * β)) (readoutsPlus g O) M N := by
      have h1 := hquant_core 1 (by rw [hβ_eq, div_self hβ.ne']) (γ / β)
        (fun x => by rw [hg_eq]; simp)
        (fun S hS s w => by rw [hg_eq, hβ_eq]; exact hhalf S hS s w)
      have heq : 8 * (γ / β) / Δ = 8 * γ / (Δ * β) := by ring
      rwa [heq] at h1
    exact ⟨hclosePlus, close_readouts_of_close_readoutsPlus hclosePlus,
      tableRecovery_of_close hclosePlus⟩

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] in
/-- **Anchor spread from margin.** If seeing never settles the choice by margin `m`, then every
record on `O` has two anchors whose payoffs differ by at least `2 * m`. -/
theorem exists_hasAnchors_of_unsettledBy {g : (∀ i, A i) → ℝ} {O : Finset ι} {m : ℝ}
    (h : UnsettledBy m g O) : ∃ z₁ z₂, HasAnchors (2 * m) g O z₁ z₂ := by
  choose z₁ hz₁ hg₁ using fun w => (h w).1
  choose z₂ hz₂ hg₂ using fun w => (h w).2
  exact ⟨z₁, z₂, fun w => ⟨hz₁ w, hz₂ w, by linarith [hg₁ w, hg₂ w]⟩⟩

end ChoicesCausalModels.Causal.WorldModels
