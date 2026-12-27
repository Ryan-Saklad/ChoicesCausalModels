module

public import ChoicesCausalModels.Causal.WorldModels.MixedModelsCore
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

/-! # Models with the same behaviour, and with almost the same behaviour

Two models of the world are compared through the means of the read-outs, for all maps through which
the variables can pass.

* `errorsDoNotPileUp`: let the behaviour of `M` and `N` agree up to `η`. Replace the tables of `M`
  by those of `N` one after the other, effects before causes. Each replacement moves a row by at
  most `2 η` divided by the influence of its variable at that moment. The reason is that every
  model on the way behaves like `M` up to `η`, so two neighbours differ by at most `2 η`.
* `sameBehaviourBySilentEdits`: for `η = 0` the replacements are silent edits, and a silent edit
  keeps the behaviour (`SilentEdit.meanThrough_eq`).
* `behaviourDeterminesModel`: so a model is alone with its behaviour exactly when every variable
  matters in every situation. Where a variable does not matter, its law can be redrawn at will.
* `strongArrowsSurvive`: if all arrows of `M` are stronger than the errors, they are arrows of `N`,
  and all rows can be compared directly.
-/

namespace ChoicesCausalModels.Causal.WorldModels

open Finset
open ChoicesCausalModels.Foundations.Decision
open ChoicesCausalModels.Foundations.Probability
open TableSystem

universe u v

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {A : ι → Type v} [∀ i, Fintype (A i)]
  [∀ i, DecidableEq (A i)] {H : Set ((∀ i, A i) → ℝ)} {M N : TableSystem ι A} {j : ι}

/-! ### One row -/

namespace TableSystem

/-- A variable matters in a situation if and only if it has a positive influence there. -/
theorem matters_iff {x : ∀ i, A i} :
    M.Matters H j x ↔ ∃ c, 0 < c ∧ M.InfluenceAtLeast H j x c := by
  constructor
  · rintro ⟨h, hh, s, hs, a, b, hne⟩
    rcases lt_or_gt_of_ne hne with lt | lt
    · exact ⟨_, sub_pos.2 lt, h, hh, s, hs, b, a, le_rfl⟩
    · exact ⟨_, sub_pos.2 lt, h, hh, s, hs, a, b, le_rfl⟩
  · rintro ⟨c, hc, h, hh, s, hs, a, b, hab⟩
    refine ⟨h, hh, s, hs, a, b, fun eq => ?_⟩
    rw [eq, sub_self] at hab
    exact hc.not_ge hab

/-- Whether a variable matters depends only on its situation. -/
theorem SameSituation.matters {x y : ∀ i, A i} (hxy : M.SameSituation j x y)
    (h : M.Matters H j y) : M.Matters H j x := by
  obtain ⟨h, hh, s, hs, hne⟩ := h
  exact ⟨h, hh, s, fun i hi => (hs i hi).trans (by rw [hxy i hi]), hne⟩

/-- Two models that differ only in the table of `j` give the same means if `j` is set. -/
theorem meanThrough_update_congr (same : ∀ i, i ≠ j → N.row i = M.row i)
    (h : (∀ i, A i) → ℝ) (s : ∀ i, A i → A i) (a : A j) :
    N.meanThrough h (Function.update s j fun _ => a) =
      M.meanThrough h (Function.update s j fun _ => a) :=
  meanThrough_congr (fun i => by
    rcases eq_or_ne i j with rfl | hi
    · exact .inr ⟨a, Function.update_self _ _ _⟩
    · exact .inl (same i hi)) h

end TableSystem

/-- **One row.** Let `N` make no variable that `j` reaches in `M` a cause of `j`. If the behaviour
of the two models agrees up to `η₁`, and up to `η₂` whenever `j` is set, then the rows of `j` agree
up to `η₁ + η₂` divided by the influence of `j` in `M`. -/
theorem RowsWithin.of_close {η₁ η₂ : ℝ} (hno : ∀ i, M.Reaches j i → ¬ N.Arrow i j)
    (h₁ : Close η₁ H M N)
    (h₂ : ∀ h ∈ H, ∀ s a, |M.meanThrough h (Function.update s j fun _ => a) -
      N.meanThrough h (Function.update s j fun _ => a)| ≤ η₂) :
    RowsWithin (η₁ + η₂) H j M N := by
  rintro x c hc ⟨h, hh, s, hs, a, b, hab⟩
  obtain ⟨f, hf⟩ := exists_map_expectation_sub (p := M.row j x) (q := N.row j x)
    ((M.row_law j x).sum_eq_one.trans (N.row_law j x).sum_eq_one.symm)
    (fun a => M.meanThrough h (Function.update s j fun _ => a)) a b
  have eM := M.meanThrough_update h (x := x) (fun i hi => hs.eq_of_arrow hi) f
  have eN := N.meanThrough_update h (x := x) (fun i hi => hs i fun hr => hno i hr hi) f
  have b₁ := (abs_le.1 (h₁ h hh (Function.update s j f))).2
  have b₂ := (abs_le.1 (abs_expectation_le_of_abs_le (N.row_law j x)
    fun a => h₂ h hh s (f a))).1
  rw [expectation_sub] at b₂
  rw [le_div_iff₀ hc]
  have scaled := mul_le_mul_of_nonneg_left hab (totalVariation_nonneg (M.row j x) (N.row j x))
  linarith

/-- **Replacing one table.** Let the behaviour of `K` and that of `K'` agree with the behaviour of
`M` up to `η`. If `K` and `K'` differ only in the table of `j`, then `K'` is an edit of `K` within
`2 η`. -/
theorem EditWithin.of_close {η : ℝ} {K K' : TableSystem ι A} (hK : Close η H M K)
    (hK' : Close η H M K') (same : ∀ i, i ≠ j → K'.row i = K.row i) :
    EditWithin (2 * η) H j K K' := by
  refine ⟨same, ?_⟩
  rw [← add_zero (2 * η)]
  refine .of_close (fun i hr => K'.not_arrow_of_reaches ((reaches_congr same).2 hr))
    (fun h hh s => ?_) fun h _ s a => ?_
  · have tri := abs_sub_le (K.meanThrough h s) (M.meanThrough h s) (K'.meanThrough h s)
    rw [abs_sub_comm (K.meanThrough h s) (M.meanThrough h s)] at tri
    linarith [hK h hh s, hK' h hh s]
  · rw [meanThrough_update_congr same, sub_self, abs_zero]

/-! ### Replacing the tables one after the other -/

/-- **Errors do not pile up.** Each replacement moves a row by at most `2 η` divided by the
influence of its variable at that moment. -/
theorem errorsDoNotPileUp : ErrorsDoNotPileUp := by
  intro ι _ _ A _ _ H M N η hclose order horder
  let U (t : Fin (Fintype.card ι + 1)) : Finset ι := {i | t ≤ (order.symm i).castSucc}
  have mem {t : Fin (Fintype.card ι + 1)} {i : ι} : i ∈ U t ↔ t ≤ (order.symm i).castSucc := by
    simp [U]
  have hU (t : Fin (Fintype.card ι + 1)) : M.CauseClosed (U t) := fun k hk i hi =>
    mem_coe.2 (mem.2 ((mem.1 (mem_coe.1 hk)).trans
      (Fin.castSucc_le_castSucc_iff.2 (horder i k hi).le)))
  refine ⟨fun t => M.mix N (U t) (hU t), ?_, ?_, fun t => ?_⟩
  · refine TableSystem.ext (funext fun i => ?_)
    rw [mix_row, ite_eq_left (mem.2 (Fin.zero_le _))]
  · refine TableSystem.ext (funext fun i => ?_)
    rw [mix_row, ite_eq_right fun h => (mem.1 h).not_gt (Fin.castSucc_lt_last _)]
  · refine .of_close (hclose.mix _ _) (hclose.mix _ _) fun i hi => ?_
    have place : t ≠ order.symm i := by
      rintro rfl
      exact hi (order.apply_symm_apply i).symm
    have : i ∈ U t.succ ↔ i ∈ U t.castSucc := by
      rw [mem, mem, Fin.succ_le_castSucc_iff, Fin.castSucc_le_castSucc_iff]
      exact ⟨le_of_lt, fun h => lt_of_le_of_ne h place⟩
    simp only [mix_row, this]

omit [DecidableEq ι] [∀ i, DecidableEq (A i)] in
/-- The order determines the models on the way from `M` to `N`: a variable has its table of `M`
until its turn comes, and its table of `N` from then on. -/
theorem row_eq_of_steps {order : Fin (Fintype.card ι) ≃ ι}
    {K : Fin (Fintype.card ι + 1) → TableSystem ι A} (h0 : K 0 = M) (hlast : K (Fin.last _) = N)
    (same : ∀ t i, i ≠ order t → (K t.succ).row i = (K t.castSucc).row i)
    (t : Fin (Fintype.card ι + 1)) (i : ι) :
    (K t).row i = if t ≤ (order.symm i).castSucc then M.row i else N.row i := by
  split_ifs with ht
  · induction t using Fin.induction with
    | zero => rw [h0]
    | succ t ih =>
      have lt : t < order.symm i := Fin.succ_le_castSucc_iff.1 ht
      rw [same t i fun eq => lt.ne (by rw [eq, order.symm_apply_apply])]
      exact ih (Fin.castSucc_le_castSucc_iff.2 lt.le)
  · induction t using Fin.reverseInduction with
    | last => rw [hlast]
    | cast t ih =>
      have lt : order.symm i < t := not_le.1 fun le => ht (Fin.castSucc_le_castSucc_iff.2 le)
      rw [← same t i fun eq => lt.ne (by rw [eq, order.symm_apply_apply])]
      exact ih fun le => lt.not_ge (Fin.succ_le_castSucc_iff.1 le).le

omit [∀ i, DecidableEq (A i)] in
/-- Every model has an order that lists effects before causes. -/
theorem TableSystem.exists_effectsFirst (M : TableSystem ι A) : ∃ order, M.EffectsFirst order := by
  obtain ⟨rank, hrank⟩ := M.exists_rank
  let e := Fintype.equivFin ι
  let f : Fin (Fintype.card ι) → ℕᵒᵈ := fun t => OrderDual.toDual (rank (e.symm t))
  refine ⟨(Tuple.sort f).trans e.symm, fun i k hik => (Tuple.monotone_sort f).reflect_lt ?_⟩
  simpa [f] using hrank i k hik

/-! ### The same behaviour -/

/-- A silent edit is an edit within zero. -/
theorem silentEdit_iff : SilentEdit H j M N ↔ EditWithin 0 H j M N := by
  refine and_congr_right fun _ => ⟨fun h x c hc hi => ?_, fun h x hx => ?_⟩
  · rw [h x (matters_iff.2 ⟨c, hc, hi⟩), totalVariation_self, zero_div]
  · obtain ⟨c, hc, hi⟩ := matters_iff.1 hx
    have := h x c hc hi
    rw [zero_div] at this
    exact (totalVariation_eq_zero_iff.1 (this.antisymm (totalVariation_nonneg _ _))).symm

/-- **A silent edit keeps the behaviour.** The means of all read-outs stay the same for all maps. -/
theorem SilentEdit.meanThrough_eq (hedit : SilentEdit H j M N) {h : (∀ i, A i) → ℝ} (hh : h ∈ H)
    (s : ∀ i, A i → A i) : N.meanThrough h s = M.meanThrough h s := by
  obtain ⟨same, rows⟩ := hedit
  rcases isEmpty_or_nonempty (∀ i, A i) with hA | hA
  · rw [meanThrough_of_isEmpty, meanThrough_of_isEmpty]
  refine M.maps_induction (M.causeClosed_not_reaches j)
    (P := fun s => N.meanThrough h s = M.meanThrough h s) (fun s x hs => ?_)
    (fun s x l hl _ hs ih => ?_) s
  · have hs : M.Reads j x s := fun i hi => hs i hi
    have hsN (i : ι) (hi : N.Arrow i j) : s i = fun _ => x i :=
      hs i fun hr => N.not_arrow_of_reaches ((reaches_congr same).2 hr) hi
    rw [M.meanThrough_eq h fun i hi => hs.eq_of_arrow hi, N.meanThrough_eq h hsN]
    simp only [meanThrough_update_congr same]
    by_cases hm : M.Matters H j x
    · rw [rows x hm]
    · have const (a : A j) : M.meanThrough h (Function.update s j fun _ => a) =
          M.meanThrough h (Function.update s j fun _ => hA.some j) := by
        by_contra hne
        exact hm ⟨h, hh, s, hs, _, _, hne⟩
      simp only [const]
      rw [expectation_const_of_sum (M.row_law j x).sum_eq_one,
        expectation_const_of_sum (N.row_law j x).sum_eq_one]
  · have row : N.row l = M.row l := same l (by
      rintro rfl
      exact hl .refl)
    rw [M.meanThrough_eq h hs, N.meanThrough_eq h fun i hi => hs i ((arrow_congr row).1 hi), row]
    simp only [ih]

/-- A silent edit gives a model with the same behaviour. -/
theorem SilentEdit.close (hedit : SilentEdit H j M N) : Close 0 H M N := fun h hh s => by
  rw [hedit.meanThrough_eq hh, sub_self, abs_zero]

/-- Differences of behaviour add up. -/
theorem Close.trans {η θ : ℝ} {K : TableSystem ι A} (h₁ : Close η H M K) (h₂ : Close θ H K N) :
    Close (η + θ) H M N := fun h hh s =>
  (abs_sub_le _ _ _).trans (add_le_add (h₁ h hh s) (h₂ h hh s))

/-- Silent edits of any number of variables keep the behaviour. -/
theorem ReachedBy.close {order : Fin (Fintype.card ι) ≃ ι}
    (hreach : ReachedBy (SilentEdit H) order M N) : Close 0 H M N := by
  obtain ⟨K, h0, hlast, hstep⟩ := hreach
  have all (t : Fin (Fintype.card ι + 1)) : Close 0 H M (K t) := by
    induction t using Fin.induction with
    | zero =>
      intro h _ s
      rw [h0, sub_self, abs_zero]
    | succ t ih => simpa using ih.trans (hstep t).close
  exact hlast ▸ all (Fin.last _)

/-- **All models with the same behaviour** are reached by silent edits, one for each variable, in
every order that lists effects before causes. -/
theorem sameBehaviourBySilentEdits : SameBehaviourBySilentEdits := by
  intro ι _ _ A _ _ H M N
  have steps (order : Fin (Fintype.card ι) ≃ ι) (horder : M.EffectsFirst order)
      (hclose : Close 0 H M N) : ReachedBy (SilentEdit H) order M N := by
    obtain ⟨K, h0, hlast, hstep⟩ := errorsDoNotPileUp H M N 0 hclose order horder
    exact ⟨K, h0, hlast, fun t => silentEdit_iff.2 (by simpa using hstep t)⟩
  obtain ⟨order, horder⟩ := M.exists_effectsFirst
  exact ⟨⟨fun h => ⟨order, steps order horder h⟩, fun ⟨_, h⟩ => h.close⟩, ⟨order, horder⟩, steps⟩

/-! ### The only model with its behaviour -/

/-- **Redrawing one law.** If the variable `j` does not matter in its situation in `x`, every other
law for `j` in this situation gives a model with the same behaviour. -/
theorem silentEdit_redraw {x : ∀ i, A i} (hm : ¬ M.Matters H j x) (p : A j → ℝ)
    (hp : IsProbVec p) : SilentEdit H j M (M.redraw j x p hp) := by
  refine ⟨fun i hi => Function.update_of_ne hi _ _, fun y hy => ?_⟩
  simp only [redraw, Function.update_self]
  exact ite_eq_right fun hxy => hm (hxy.matters hy)

/-- **When behaviour determines the model.** No other model has the behaviour of `M` if and only if
in `M` every variable matters in every situation. -/
theorem behaviourDeterminesModel : BehaviourDeterminesModel := by
  intro ι _ _ A _ _ _ H M
  refine ⟨fun h j x => ?_, fun h N hN => ?_⟩
  · by_contra hm
    have row (p : A j → ℝ) (hp : IsProbVec p) : p = M.row j x := by
      have eq := congrArg (fun K => K.row j x) (h _ (silentEdit_redraw hm p hp).close)
      have here : M.SameSituation j x x := fun _ _ => rfl
      simpa [redraw, here] using eq
    obtain ⟨a, b, hab⟩ := exists_pair_ne (A j)
    have := congrFun ((row _ (isProbVec_dirac a)).trans (row _ (isProbVec_dirac b)).symm) a
    simp [hab] at this
  · obtain ⟨-, ⟨order, horder⟩, steps⟩ := sameBehaviourBySilentEdits H M N
    obtain ⟨K, h0, hlast, hstep⟩ := steps order horder hN
    have all (t : Fin (Fintype.card ι + 1)) : K t = M := by
      induction t using Fin.induction with
      | zero => exact h0
      | succ t ih =>
        obtain ⟨same, rows⟩ := hstep t
        rw [ih] at same rows
        refine TableSystem.ext (funext fun i => ?_)
        rcases eq_or_ne i (order t) with rfl | hi
        · exact funext fun x => rows x (h _ x)
        · exact same i hi
    exact hlast.symm.trans (all _)

/-! ### Strong arrows -/

/-- **Strong arrows survive.** If all arrows of `M` are stronger than the errors, they are arrows
of `N`, and all rows of `N` are those of `M` up to `2 η` divided by the influence. -/
theorem strongArrowsSurvive : StrongArrowsSurvive := by
  intro ι _ _ A _ _ H M N η hclose
  have direct (j : ι) (hno : ∀ i, M.Reaches j i → ¬ N.Arrow i j) : RowsWithin (2 * η) H j M N := by
    rw [two_mul]
    exact .of_close hno hclose fun h hh s a => hclose h hh _
  refine ⟨direct, fun strong => ?_⟩
  obtain ⟨rank, hrank⟩ := M.exists_rank
  -- Go from the last variable to the first: the arrows into later variables are known.
  have key (k : ι) (later : ∀ l, rank k < rank l → ∀ i, M.Arrow i l → N.Arrow i l) :
      RowsWithin (2 * η) H k M N := by
    refine direct k fun i hr => N.not_arrow_of_reaches ?_
    unfold Reaches at hr
    induction hr with
    | refl => exact .refl
    | @tail b c hkb hbc ih =>
      exact ih.tail (later c ((rank_le_of_reaches hrank hkb).trans_lt (hrank b c hbc)) b hbc)
  have arrows (k : ι) : ∀ i, M.Arrow i k → N.Arrow i k := by
    induction hn : univ.sup rank - rank k using Nat.strong_induction_on generalizing k with
    | _ n ih =>
      intro i hik
      have rows := key k fun l hl => ih _ (by
        have : rank l ≤ univ.sup rank := le_sup (mem_univ l)
        omega) l rfl
      obtain ⟨x, a, c, c', hc, hc', hI, hI', lt⟩ := strong i k hik
      by_contra hno
      have same : N.row k (Function.update x i a) = N.row k x := by
        by_contra hne
        exact hno ⟨x, a, hne⟩
      have b₁ := rows x c hc hI
      have b₂ := rows _ c' hc' hI'
      rw [same, totalVariation_comm] at b₂
      exact lt.not_ge ((tv_triangle _ (N.row k x) _).trans (add_le_add b₁ b₂))
  exact ⟨fun i k => arrows k i, fun j => key j fun l _ => arrows l⟩

end ChoicesCausalModels.Causal.WorldModels
