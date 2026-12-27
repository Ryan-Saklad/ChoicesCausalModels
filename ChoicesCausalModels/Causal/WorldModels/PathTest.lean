module

public import ChoicesCausalModels.Causal.WorldModels.SameBehaviour

@[expose] public section

/-! # The path test: when a variable matters

A variable matters in a situation if the value it is set to makes a difference to the mean of some
read-out under some maps. The definition quantifies over all maps and speaks of means. The test
looks at one state at a time: a path of arrows that act in this state has to lead from the variable
to one that changes a read-out there (`pathTest`).

* If the last variable of such a path changes a read-out, it matters, and an arrow that acts passes
  this on to its cause (`TableSystem.ActsAt.matters`). For this the effect is aimed: a map sends
  the values that the cause makes more likely to a good value, and all others to a bad one.
* If a variable matters, set the variables that are still random one after the other, causes before
  effects. Either the difference survives, or it goes through the variable that is set, and then an
  arrow acts (`TableSystem.exists_path_of_ne`).
* With `behaviourDeterminesModel` this is a test for whether a model is the only one with its
  behaviour (`behaviour_determines_model_iff_paths`).
-/

namespace ChoicesCausalModels.Causal.WorldModels

open ChoicesCausalModels.Foundations.Decision
open ChoicesCausalModels.Foundations.Probability
open TableSystem

universe u v

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {A : ι → Type v} [∀ i, Fintype (A i)]
  [∀ i, DecidableEq (A i)] {H : Set ((∀ i, A i) → ℝ)} {M : TableSystem ι A} {j k : ι}
  {y : ∀ i, A i}

namespace TableSystem

/-! ### From a path to a difference -/

/-- A variable that changes a read-out in the state `y` matters in its situation in `y`. -/
theorem matters_of_readout {h : (∀ i, A i) → ℝ} (hh : h ∈ H) {a : A k}
    (hne : h (Function.update y k a) ≠ h y) : M.Matters H k y := by
  refine ⟨h, hh, fun i _ => y i, fun _ _ => rfl, a, y k, ?_⟩
  rwa [update_const, update_const, meanThrough_const, meanThrough_const,
    Function.update_eq_self]

/-- **One arrow back.** If the arrow `j → k` acts in the state `y` and `k` matters there, then `j`
matters there. -/
theorem ActsAt.matters (hact : M.ActsAt y j k) (hk : M.Matters H k y) : M.Matters H j y := by
  obtain ⟨a, hrow⟩ := hact
  obtain ⟨h, hh, s, hs, b₁, b₂, hne⟩ := hk
  have arrow : M.Arrow j k := ⟨y, a, hrow⟩
  have hjk : j ≠ k := M.ne_of_arrow arrow
  have hsj : s j = fun _ => y j := hs.eq_of_arrow arrow
  have reads (f : A k → A k) : M.Reads j y (Function.update s k f) := fun i hi => by
    have hik : i ≠ k := by
      rintro rfl
      exact hi (.single arrow)
    rw [Function.update_of_ne hik]
    exact hs i fun hr => hi (.head arrow hr)
  have back (f : A k → A k) : Function.update (Function.update s k f) j (fun _ => y j) =
      Function.update s k f := by
    rw [← hsj, ← Function.update_of_ne hjk f s, Function.update_eq_self]
  by_cases hG : ∃ b, M.meanThrough h (Function.update (Function.update s k fun _ => b) j
      fun _ => a) ≠ M.meanThrough h (Function.update s k fun _ => b)
  · -- The value of `j` makes a difference while `k` is set.
    obtain ⟨b, hG⟩ := hG
    exact ⟨h, hh, Function.update s k fun _ => b, reads _, a, y j, by rwa [back]⟩
  · -- Otherwise the difference goes through `k`: aim `k`.
    push Not at hG
    obtain ⟨f, hf⟩ := exists_map_expectation_sub (p := M.row k (Function.update y j a))
      (q := M.row k y) ((M.row_law k _).sum_eq_one.trans (M.row_law k y).sum_eq_one.symm)
      (fun b => M.meanThrough h (Function.update s k fun _ => b)) b₁ b₂
    refine ⟨h, hh, Function.update s k f, reads f, a, y j, fun eq => hrow ?_⟩
    have causes (i : ι) (hi : M.Arrow i k) :
        Function.update s j (fun _ => a) i = fun _ => Function.update y j a i := by
      rcases eq_or_ne i j with rfl | hij
      · rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hij, Function.update_of_ne hij]
        exact hs.eq_of_arrow hi
    rw [back, Function.update_comm hjk.symm, M.meanThrough_update h causes f,
      M.meanThrough_update h (fun i hi => hs.eq_of_arrow hi) f] at eq
    simp only [Function.update_comm hjk, hG] at eq
    rw [eq, sub_self] at hf
    exact totalVariation_eq_zero_iff.1
      ((mul_eq_zero.1 hf.symm).resolve_left (sub_ne_zero.2 hne))

/-! ### From a difference to a path -/

/-- **From a difference to a path.** Let the maps `s` set `j` to `a`, and let the mean of `h` change
when `j` is set to `b` instead. Then there is a state in which every other variable that `s` sets
has its value, and in which a path of acting arrows leads from `j` to a variable that changes
`h`. -/
theorem exists_path_of_ne [Nonempty (∀ i, A i)] (M : TableSystem ι A) (h : (∀ i, A i) → ℝ)
    (s : ∀ i, A i → A i) (j : ι) (a b : A j) (hj : s j = fun _ => a)
    (hne : M.meanThrough h s ≠ M.meanThrough h (Function.update s j fun _ => b)) :
    ∃ y : ∀ i, A i, (∀ i, i ≠ j → ∀ c, (s i = fun _ => c) → y i = c) ∧
      ∃ k, Relation.ReflTransGen (M.ActsAt y) j k ∧ ∃ c, h (Function.update y k c) ≠ h y := by
  revert j
  refine M.maps_induction (U := Set.univ) (fun _ _ _ _ => trivial)
    (P := fun s => ∀ j (a b : A j), (s j = fun _ => a) →
      M.meanThrough h s ≠ M.meanThrough h (Function.update s j fun _ => b) →
      ∃ y : ∀ i, A i, (∀ i, i ≠ j → ∀ c, (s i = fun _ => c) → y i = c) ∧
        ∃ k, Relation.ReflTransGen (M.ActsAt y) j k ∧ ∃ c, h (Function.update y k c) ≠ h y)
    (fun s x hs j a b _ hne => ?_) (fun s x l _ hl hs ih j a b hj hne => ?_) s
  · -- All variables are set.
    obtain rfl : s = fun i _ => x i := funext fun i => hs i trivial
    rw [update_const, meanThrough_const, meanThrough_const] at hne
    exact ⟨x, fun i _ c hc => congrFun hc (x i), j, .refl, b, hne.symm⟩
  · -- The variable `l` is random, and all its causes are set.
    have hlj : l ≠ j := by
      rintro rfl
      exact hl a hj
    have e₁ := M.meanThrough_eq h (s := s) (j := l) (x := Function.update x j a) fun i hi => by
      rcases eq_or_ne i j with rfl | hij
      · rw [hj, Function.update_self]
      · rw [hs i hi, Function.update_of_ne hij]
    have e₂ := M.meanThrough_eq h (s := Function.update s j fun _ => b) (j := l)
      (x := Function.update x j b) fun i hi => by
        rcases eq_or_ne i j with rfl | hij
        · rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hij, hs i hi, Function.update_of_ne hij]
    simp only [Function.update_of_ne hlj] at e₂
    by_cases hG : ∃ c, M.meanThrough h (Function.update s l fun _ => c) ≠
        M.meanThrough h (Function.update (Function.update s j fun _ => b) l fun _ => c)
    · -- The difference survives when `l` is set.
      obtain ⟨c, hG⟩ := hG
      rw [Function.update_comm hlj.symm] at hG
      obtain ⟨y, hy, rest⟩ := ih c j a b (by rw [Function.update_of_ne hlj.symm, hj]) hG
      refine ⟨y, fun i hij c' hc' => hy i hij c' ?_, rest⟩
      have : i ≠ l := by
        rintro rfl
        exact hl c' hc'
      rw [Function.update_of_ne this, hc']
    · -- The difference goes through `l`: the arrow `j → l` acts, and `l` makes a difference.
      push Not at hG
      simp only [← hG] at e₂
      have hrow : M.row l (Function.update x j a) ≠ M.row l (Function.update x j b) := fun eq =>
        hne (by rw [e₁, e₂, eq])
      obtain ⟨c₁, c₂, hF⟩ : ∃ c₁ c₂, M.meanThrough h (Function.update s l fun _ => c₁) ≠
          M.meanThrough h (Function.update s l fun _ => c₂) := by
        by_contra hconst
        push Not at hconst
        refine hne ?_
        rw [e₁, e₂]
        simp only [fun c => hconst (s l c) (x l)]
        rw [expectation_const_of_sum (M.row_law l _).sum_eq_one,
          expectation_const_of_sum (M.row_law l _).sum_eq_one]
      obtain ⟨y, hy, k, path, rest⟩ := ih c₁ l c₁ c₂ (Function.update_self _ _ _)
        (by rwa [Function.update_idem])
      have hy' (i : ι) (hil : i ≠ l) (c : A i) (hc : s i = fun _ => c) : y i = c :=
        hy i hil c (by rw [Function.update_of_ne hil, hc])
      refine ⟨y, fun i _ c hc => hy' i ?_ c hc, k, .head ⟨b, ?_⟩ path, rest⟩
      · rintro rfl
        exact hl c hc
      · have r₁ : M.row l y = M.row l (Function.update x j a) := M.dependsOn_row l fun i hi => by
          rcases eq_or_ne i j with rfl | hij
          · rw [Function.update_self]
            exact hy' i hlj.symm a hj
          · rw [Function.update_of_ne hij]
            exact hy' i (M.ne_of_arrow hi) _ (hs i hi)
        have r₂ : M.row l (Function.update y j b) = M.row l (Function.update x j b) :=
          M.dependsOn_row l fun i hi => by
            rcases eq_or_ne i j with rfl | hij
            · rw [Function.update_self, Function.update_self]
            · rw [Function.update_of_ne hij, Function.update_of_ne hij]
              exact hy' i (M.ne_of_arrow hi) _ (hs i hi)
        rw [r₁, r₂]
        exact hrow.symm

end TableSystem

/-- **The path test.** A variable matters in its situation if and only if there is a state with the
same situation in which a path of acting arrows leads from it to a variable that changes a
read-out. -/
theorem pathTest : PathTest := by
  intro ι _ _ A _ _ H M j x
  constructor
  · rintro ⟨h, hh, s, hs, a, b, hne⟩
    have : Nonempty (∀ i, A i) := ⟨x⟩
    obtain ⟨y, hy, k, path, c, hc⟩ := M.exists_path_of_ne h (Function.update s j fun _ => a) j a b
      (Function.update_self _ _ _) (by rwa [Function.update_idem])
    refine ⟨y, fun i hi => ?_, k, path, h, hh, c, hc⟩
    have hij : i ≠ j := by
      rintro rfl
      exact hi .refl
    exact hy i hij _ (by rw [Function.update_of_ne hij, hs i hi])
  · rintro ⟨y, hxy, k, path, h, hh, a, ha⟩
    refine hxy.matters ?_
    clear hxy
    induction path using Relation.ReflTransGen.head_induction_on with
    | refl => exact matters_of_readout hh ha
    | head hact _ ih => exact hact.matters ih

/-- **A test for the only model with its behaviour.** Let every variable have at least two values.
No other model has the behaviour of `M` if and only if for every variable and every situation there
is a state in which a path of acting arrows leads from the variable to one that changes a
read-out. -/
theorem behaviour_determines_model_iff_paths [∀ i, Nontrivial (A i)] (H : Set ((∀ i, A i) → ℝ))
    (M : TableSystem ι A) : (∀ N, Close 0 H M N → N = M) ↔ ∀ j x, ∃ y, M.SameSituation j x y ∧
      ∃ k, Relation.ReflTransGen (M.ActsAt y) j k ∧
        ∃ h ∈ H, ∃ a, h (Function.update y k a) ≠ h y :=
  (behaviourDeterminesModel H M).trans (forall₂_congr fun j x => pathTest H M j x)

end ChoicesCausalModels.Causal.WorldModels
