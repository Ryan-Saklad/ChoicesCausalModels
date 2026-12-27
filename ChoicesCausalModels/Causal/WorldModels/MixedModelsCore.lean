module

public import ChoicesCausalModels.Causal.WorldModels.WorldModelsStatement
public import ChoicesCausalModels.Foundations.Probability.LawOn
public import ChoicesCausalModels.Foundations.Probability.TotalVariationTests

@[expose] public section

/-! # One variable at a time, and models with tables of two models

The tools for models of the world.

* `TableSystem.dependsOn_row`: the law of a variable depends only on the variables with an arrow to
  it, and no variable that `j` reaches has an arrow to `j` (`TableSystem.not_arrow_of_reaches`).
* `TableSystem.meanThrough_update`: if all causes of `j` are set, the mean is the average of the
  means with `j` set to a value, and the weights are the row of `j`.
* `TableSystem.maps_induction`: induction over the variables that are not set, causes before
  effects. With the average above it carries an identity or a bound from tasks in which many
  variables are set to all tasks. No sum over the states of a part of the variables is needed.
* `TableSystem.mix`: the model with the tables of `M` for a set of variables that contains its
  causes in `M`, and with the tables of `N` for all others. Its behaviour is as close to that of
  `M` as the behaviour of `N` is (`Close.mix`).
* `TableSystem.redraw`: the model `M` with another law for one variable in one situation.
* `exists_map_expectation_sub`: a map that turns one difference of two values into the whole
  distance of two laws.
-/

namespace ChoicesCausalModels.Causal.WorldModels

open Finset
open ChoicesCausalModels.Foundations.Graph (Acyclic)
open ChoicesCausalModels.Foundations.Decision
open ChoicesCausalModels.Foundations.Probability

universe u v

/-- **Aiming.** Let `p` and `q` have the same total mass, and let `F` have the values `F a` and
`F b`. Some map `f` with only the values `a` and `b` makes the means of `F ∘ f` under `p` and `q`
differ by `F a - F b` times the total variation of `p` and `q`. -/
theorem exists_map_expectation_sub {α : Type*} [Fintype α] {p q : α → ℝ}
    (mass : ∑ c, p c = ∑ c, q c) (F : α → ℝ) (a b : α) :
    ∃ f : α → α, expectation p (fun c => F (f c)) - expectation q (fun c => F (f c)) =
      (F a - F b) * totalVariation p q := by
  classical
  refine ⟨fun c => if q c < p c then a else b, ?_⟩
  have zero : ∑ c, (p c - q c) = 0 := by rw [sum_sub_distrib, mass, sub_self]
  calc _ = ∑ c, (p c - q c) * F (if q c < p c then a else b) := by
        simp only [expectation, ← sum_sub_distrib, sub_mul]
    _ = ∑ c, ((F a - F b) * (if q c < p c then p c - q c else 0) + (p c - q c) * F b) :=
        sum_congr rfl fun c _ => by split_ifs <;> ring
    _ = _ := by
        rw [sum_add_distrib, ← sum_mul, zero, zero_mul, add_zero, ← mul_sum,
          totalVariation_eq_sum_filter mass, sum_filter]

variable {ι : Type u} [DecidableEq ι] {A : ι → Type v} [∀ i, Fintype (A i)]

namespace TableSystem

/-! ### The graph -/

/-- The variables can be ranked so that every arrow leads to a higher rank. -/
theorem exists_rank (M : TableSystem ι A) :
    ∃ rank : ι → ℕ, ∀ i k, M.Arrow i k → rank i < rank k := by
  obtain ⟨causes, ⟨rank, hrank⟩, hlocal⟩ := M.acyclic
  refine ⟨rank, fun i k ⟨x, a, hne⟩ => hrank k i ?_⟩
  by_contra hi
  refine hne (hlocal k fun l hl => Function.update_of_ne ?_ _ _)
  rintro rfl
  exact hi (mem_coe.1 hl)

/-- A variable has no lower rank than a variable that reaches it. -/
theorem rank_le_of_reaches {M : TableSystem ι A} {rank : ι → ℕ}
    (hrank : ∀ i k, M.Arrow i k → rank i < rank k) {i j : ι} (h : M.Reaches j i) :
    rank j ≤ rank i := by
  unfold Reaches at h
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => exact ih.trans (hrank _ _ hbc).le

/-- No variable that `j` reaches has an arrow to `j`. -/
theorem not_arrow_of_reaches (M : TableSystem ι A) {i j : ι} (h : M.Reaches j i) :
    ¬ M.Arrow i j := by
  obtain ⟨rank, hrank⟩ := M.exists_rank
  exact fun h' => (hrank _ _ h').not_ge (rank_le_of_reaches hrank h)

/-- No variable has an arrow to itself. -/
theorem ne_of_arrow (M : TableSystem ι A) {i k : ι} (h : M.Arrow i k) : i ≠ k := by
  rintro rfl
  exact M.not_arrow_of_reaches .refl h

/-- The law of the variable `k` depends only on the variables with an arrow to `k`. -/
theorem dependsOn_row [Finite ι] (M : TableSystem ι A) (k : ι) :
    DependsOn (M.row k) {i | M.Arrow i k} := by
  have := Fintype.ofFinite ι
  obtain ⟨C, hC⟩ := exists_smallest_dependsOn (M.row k)
  refine ((hC C).2 Subset.rfl).mono fun i hi => ?_
  by_contra hno
  refine notMem_erase i univ ((hC (univ.erase i)).1 (fun x y hxy => ?_) hi)
  have hy : y = Function.update x i (y i) := by
    funext l
    rcases eq_or_ne l i with rfl | hl
    · rw [Function.update_self]
    · rw [Function.update_of_ne hl]
      exact (hxy l (by simp [hl])).symm
  by_contra hne
  refine hno ⟨x, y i, fun eq => hne ?_⟩
  rw [hy]
  exact eq.symm

/-- In the same situation a variable has the same law. -/
theorem SameSituation.row_eq [Finite ι] {M : TableSystem ι A} {j : ι} {x y : ∀ i, A i}
    (h : M.SameSituation j x y) : M.row j y = M.row j x :=
  M.dependsOn_row j fun i hi => h i fun hr => M.not_arrow_of_reaches hr hi

/-- Maps that put `j` in its situation in `x` set all causes of `j` to their values in `x`. -/
theorem Reads.eq_of_arrow {M : TableSystem ι A} {j : ι} {x : ∀ i, A i} {s : ∀ i, A i → A i}
    (hs : M.Reads j x s) {i : ι} (hi : M.Arrow i j) : s i = fun _ => x i :=
  hs i fun hr => M.not_arrow_of_reaches hr hi

/-- The arrows to `k` depend only on the table of `k`. -/
theorem arrow_congr {M N : TableSystem ι A} {k : ι} (h : N.row k = M.row k) {i : ι} :
    N.Arrow i k ↔ M.Arrow i k := by
  unfold Arrow ActsAt
  rw [h]

private theorem Reaches.of_rows {M N : TableSystem ι A} {j : ι}
    (h : ∀ i, i ≠ j → N.row i = M.row i) {i : ι} (hr : M.Reaches j i) : N.Reaches j i := by
  unfold Reaches at hr
  induction hr with
  | refl => exact .refl
  | @tail b c _ hbc ih =>
    rcases eq_or_ne c j with rfl | hc
    · exact .refl
    · exact ih.tail ((arrow_congr (h c hc)).2 hbc)

/-- The variables that `j` reaches do not depend on the table of `j`. -/
theorem reaches_congr {M N : TableSystem ι A} {j : ι} (h : ∀ i, i ≠ j → N.row i = M.row i)
    {i : ι} : N.Reaches j i ↔ M.Reaches j i :=
  ⟨.of_rows fun i hi => (h i hi).symm, .of_rows h⟩

/-- The set `U` contains every variable with an arrow into `U`. -/
def CauseClosed (M : TableSystem ι A) (U : Set ι) : Prop :=
  ∀ k ∈ U, ∀ i, M.Arrow i k → i ∈ U

/-- The variables that `j` does not reach contain their causes. -/
theorem causeClosed_not_reaches (M : TableSystem ι A) (j : ι) :
    M.CauseClosed {i | ¬ M.Reaches j i} :=
  fun _ hk _ hi hr => hk (Relation.ReflTransGen.tail hr hi)

/-! ### Laws and means -/

section Law

variable [Fintype ι] [∀ i, DecidableEq (A i)]

omit [DecidableEq ι] [Fintype ι] in
/-- A variable that is set to `c` has the value `c`. -/
theorem pushMass_const_row (M : TableSystem ι A) (i : ι) (x : ∀ i, A i) (c a : A i) :
    pushMass (fun _ => c) (M.row i x) a = if c = a then 1 else 0 := by
  by_cases h : c = a <;> simp [pushMass, h, (M.row_law i x).sum_eq_one]

omit [DecidableEq ι] in
/-- The probabilities are not negative, whatever maps the variables pass through. -/
theorem lawThrough_nonneg (M : TableSystem ι A) (s : ∀ i, A i → A i) (x : ∀ i, A i) :
    0 ≤ M.lawThrough s x :=
  prod_nonneg fun i _ => pushMass_nonneg _ (M.row_law i x).nonneg _

/-- Two models give the same means if they have the same table for each variable that is not
set. -/
theorem meanThrough_congr {M N : TableSystem ι A} {s : ∀ i, A i → A i}
    (hs : ∀ i, N.row i = M.row i ∨ ∃ a, s i = fun _ => a) (h : (∀ i, A i) → ℝ) :
    N.meanThrough h s = M.meanThrough h s := by
  have law : N.lawThrough s = M.lawThrough s := by
    funext x
    refine prod_congr rfl fun i _ => ?_
    rcases hs i with eq | ⟨a, eq⟩
    · rw [eq]
    · rw [eq, pushMass_const_row, pushMass_const_row]
  rw [meanThrough, meanThrough, law]

/-- If every variable is set to its value in `c`, the state is `c`. -/
theorem meanThrough_const (M : TableSystem ι A) (h : (∀ i, A i) → ℝ) (c : ∀ i, A i) :
    M.meanThrough h (fun i _ => c i) = h c := by
  have law (y : ∀ i, A i) : M.lawThrough (fun i _ => c i) y = if y = c then 1 else 0 := by
    simp only [lawThrough, pushMass_const_row]
    split_ifs with hy
    · subst hy
      simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
      exact prod_eq_zero (mem_univ i) (ite_eq_right (Ne.symm hi))
  simp [meanThrough, expectation, law]

omit [Fintype ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] in
/-- Setting one more variable, when all are set. -/
theorem update_const (c : ∀ i, A i) (j : ι) (a : A j) :
    (Function.update (fun i (_ : A i) => c i) j fun _ => a) =
      fun i _ => Function.update c j a i := by
  funext i b
  rcases eq_or_ne i j with rfl | hi
  · simp
  · simp [hi]

private theorem lawThrough_update (M : TableSystem ι A) (s : ∀ i, A i → A i) (j : ι)
    (f : A j → A j) (y : ∀ i, A i) :
    M.lawThrough (Function.update s j f) y =
      pushMass f (M.row j y) (y j) * ∏ i ∈ univ.erase j, pushMass (s i) (M.row i y) (y i) := by
  rw [lawThrough, ← mul_prod_erase univ _ (mem_univ j), Function.update_self]
  refine congrArg _ (prod_congr rfl fun i hi => ?_)
  rw [Function.update_of_ne (ne_of_mem_erase hi)]

/-- **One variable.** Let the maps `s` set every cause of `j` to its value in `x`. If `j` passes
through `f`, the mean is the average of the means with `j` set to `f a`, where `a` has the law
`row j x`. -/
theorem meanThrough_update (M : TableSystem ι A) (h : (∀ i, A i) → ℝ) {s : ∀ i, A i → A i}
    {j : ι} {x : ∀ i, A i} (hs : ∀ i, M.Arrow i j → s i = fun _ => x i) (f : A j → A j) :
    M.meanThrough h (Function.update s j f) =
      expectation (M.row j x) fun a => M.meanThrough h (Function.update s j fun _ => f a) := by
  have law (y : ∀ i, A i) : M.lawThrough (Function.update s j f) y =
      ∑ a, M.row j x a * M.lawThrough (Function.update s j fun _ => f a) y := by
    simp only [lawThrough_update, pushMass_const_row]
    rcases eq_or_ne (∏ i ∈ univ.erase j, pushMass (s i) (M.row i y) (y i)) 0 with h0 | h0
    · simp [h0]
    · have row : M.row j y = M.row j x := M.dependsOn_row j fun i hi => by
        have := prod_ne_zero_iff.1 h0 i (mem_erase.2 ⟨M.ne_of_arrow hi, mem_univ i⟩)
        rw [hs i hi, pushMass_const_row] at this
        by_contra hxy
        exact this (ite_eq_right (Ne.symm hxy))
      rw [row, pushMass, sum_mul]
      exact sum_congr rfl fun a _ => by split_ifs <;> simp
  simp only [meanThrough, expectation, law, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun y _ => mul_assoc _ _ _

/-- The same average with the map that `s` has for `j`. -/
theorem meanThrough_eq (M : TableSystem ι A) (h : (∀ i, A i) → ℝ) {s : ∀ i, A i → A i} {j : ι}
    {x : ∀ i, A i} (hs : ∀ i, M.Arrow i j → s i = fun _ => x i) :
    M.meanThrough h s =
      expectation (M.row j x) fun a => M.meanThrough h (Function.update s j fun _ => s j a) := by
  conv_lhs => rw [← Function.update_eq_self j s]
  exact M.meanThrough_update h hs (s j)

omit [∀ i, DecidableEq (A i)] in
/-- **Setting one variable after the other.** Let `U` contain its causes. A property of maps holds
for all maps if it holds for all maps that set every variable in `U`, and if it holds for `s`
whenever `s` leaves `l ∈ U` random, sets all causes of `l`, and the property holds for `s` with `l`
set to any value. -/
theorem maps_induction [Nonempty (∀ i, A i)] (M : TableSystem ι A) {U : Set ι}
    (hU : M.CauseClosed U) {P : (∀ i, A i → A i) → Prop}
    (base : ∀ (s : ∀ i, A i → A i) (x : ∀ i, A i), (∀ i ∈ U, s i = fun _ => x i) → P s)
    (step : ∀ (s : ∀ i, A i → A i) (x : ∀ i, A i), ∀ l ∈ U, (∀ a, s l ≠ fun _ => a) →
      (∀ i, M.Arrow i l → s i = fun _ => x i) → (∀ a, P (Function.update s l fun _ => a)) → P s)
    (s : ∀ i, A i → A i) : P s := by
  classical
  obtain ⟨rank, hrank⟩ := M.exists_rank
  let random (s : ∀ i, A i → A i) : Finset ι := {i | i ∈ U ∧ ∀ a, s i ≠ fun _ => a}
  have mem {s : ∀ i, A i → A i} {i : ι} : i ∈ random s ↔ i ∈ U ∧ ∀ a, s i ≠ fun _ => a := by
    simp [random]
  induction hn : #(random s) using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    let x : ∀ i, A i := fun i =>
      if h : ∃ a, s i = fun _ => a then h.choose else Classical.arbitrary (∀ i, A i) i
    have hx {i : ι} (h : ∃ a, s i = fun _ => a) : s i = fun _ => x i := by
      simp only [x, dite_eq_left h]
      exact h.choose_spec
    by_cases hall : ∀ i ∈ U, ∃ a, s i = fun _ => a
    · exact base s x fun i hi => hx (hall i hi)
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      obtain ⟨l, hl, hmin⟩ := exists_min_image (random s) rank ⟨i₀, mem.2 hi₀⟩
      obtain ⟨hlU, hl⟩ := mem.1 hl
      refine step s x l hlU hl (fun i hi => hx ?_) fun a => ih _ ?_ _ rfl
      · by_contra hno
        push Not at hno
        exact (hrank i l hi).not_ge (hmin i (mem.2 ⟨hU l hlU i hi, hno⟩))
      · rw [← hn]
        refine card_lt_card ((ssubset_iff_of_subset fun i hi => ?_).2 ⟨l, mem.2 ⟨hlU, hl⟩, ?_⟩)
        · obtain ⟨hiU, hi⟩ := mem.1 hi
          rcases eq_or_ne i l with rfl | hil
          · exact mem.2 ⟨hiU, hl⟩
          · rw [Function.update_of_ne hil] at hi
            exact mem.2 ⟨hiU, hi⟩
        · exact fun h => (mem.1 h).2 a (Function.update_self _ _ _)

/-- The probabilities of all states add up to one, whatever maps the variables pass through. -/
theorem isProbVec_lawThrough [Nonempty (∀ i, A i)] (M : TableSystem ι A) (s : ∀ i, A i → A i) :
    IsProbVec (M.lawThrough s) := by
  refine ⟨M.lawThrough_nonneg s, ?_⟩
  have one : M.meanThrough (fun _ => 1) s = 1 := by
    refine M.maps_induction (U := Set.univ) (fun _ _ _ _ => trivial)
      (P := fun s => M.meanThrough (fun _ => 1) s = 1) (fun s x hs => ?_)
      (fun s x l _ _ hs ih => ?_) s
    · rw [show s = fun i _ => x i from funext fun i => hs i trivial, meanThrough_const]
    · rw [M.meanThrough_eq _ hs]
      simp only [ih]
      exact expectation_const_of_sum (M.row_law l x).sum_eq_one 1
  simpa [meanThrough, expectation] using one

/-- A mean of a function with values in `[-V, V]` lies in `[-V, V]`. -/
theorem abs_meanThrough_le [Nonempty (∀ i, A i)] (M : TableSystem ι A) {h : (∀ i, A i) → ℝ}
    {V : ℝ} (bound : ∀ x, |h x| ≤ V) (s : ∀ i, A i → A i) : |M.meanThrough h s| ≤ V :=
  abs_expectation_le_of_abs_le (M.isProbVec_lawThrough s) bound

omit [DecidableEq ι] in
/-- Without states all means are zero. -/
theorem meanThrough_of_isEmpty [DecidableEq ι] [IsEmpty (∀ i, A i)] (M : TableSystem ι A)
    (h : (∀ i, A i) → ℝ) (s : ∀ i, A i → A i) : M.meanThrough h s = 0 := by
  simp [meanThrough, expectation]

end Law

/-! ### Models from two groups of variables -/

section Build

variable [Fintype ι]

omit [DecidableEq ι] [∀ i, Fintype (A i)] in
/-- Tables have no cycle if the variables fall into two groups, no variable of the second group is
a cause of one in the first, and within each group causes have a lower rank. -/
theorem acyclic_of_groups {row : ∀ i, (∀ j, A j) → A i → ℝ} (V : Set ι) (r₁ r₂ : ι → ℕ)
    (h₁ : ∀ k ∉ V, DependsOn (row k) {i | i ∉ V ∧ r₁ i < r₁ k})
    (h₂ : ∀ k ∈ V, DependsOn (row k) {i | i ∈ V → r₂ i < r₂ k}) :
    ∃ causes : ι → Finset ι, Acyclic causes ∧ ∀ i, DependsOn (row i) (causes i) := by
  classical
  let rank : ι → ℕ := fun i => if i ∈ V then univ.sup r₁ + 1 + r₂ i else r₁ i
  refine ⟨fun k => {i | rank i < rank k}, ⟨rank, fun k i hi => (mem_filter.1 hi).2⟩, fun k => ?_⟩
  by_cases hk : k ∈ V
  · refine (h₂ k hk).mono fun i hi => mem_coe.2 (mem_filter.2 ⟨mem_univ i, ?_⟩)
    by_cases hiV : i ∈ V
    · simp only [rank, ite_eq_left hk, ite_eq_left hiV]
      exact Nat.add_lt_add_left (hi hiV) _
    · simp only [rank, ite_eq_left hk, ite_eq_right hiV]
      have : r₁ i ≤ univ.sup r₁ := le_sup (mem_univ i)
      omega
  · refine (h₁ k hk).mono fun i hi => mem_coe.2 (mem_filter.2 ⟨mem_univ i, ?_⟩)
    simp only [rank, ite_eq_right hk, ite_eq_right hi.1]
    exact hi.2

/-- The model with the tables of `M` for the variables in `U` and those of `N` for all others,
where `U` contains its causes in `M`. -/
def mix (M N : TableSystem ι A) (U : Finset ι) (hU : M.CauseClosed U) : TableSystem ι A where
  row i := if i ∈ U then M.row i else N.row i
  row_law i x := by
    split_ifs
    exacts [M.row_law i x, N.row_law i x]
  acyclic := by
    obtain ⟨r₁, h₁⟩ := M.exists_rank
    obtain ⟨r₂, h₂⟩ := N.exists_rank
    refine acyclic_of_groups {i | i ∉ U} r₁ r₂ (fun k hk => ?_) fun k hk => ?_
    · have hk : k ∈ U := not_not.1 hk
      rw [ite_eq_left hk]
      exact (M.dependsOn_row k).mono fun i hi => ⟨not_not.2 (hU k hk i hi), h₁ i k hi⟩
    · have hk : k ∉ U := hk
      rw [ite_eq_right hk]
      exact (N.dependsOn_row k).mono fun i hi _ => h₂ i k hi

theorem mix_row (M N : TableSystem ι A) (U : Finset ι) (hU : M.CauseClosed U) (i : ι) :
    (M.mix N U hU).row i = if i ∈ U then M.row i else N.row i := rfl

open scoped Classical in
/-- The model `M` with the new law `p` for the variable `j` in its situation in `x`. -/
noncomputable def redraw (M : TableSystem ι A) (j : ι) (x : ∀ i, A i) (p : A j → ℝ)
    (hp : IsProbVec p) : TableSystem ι A where
  row := Function.update M.row j fun y => if M.SameSituation j x y then p else M.row j y
  row_law i y := by
    rcases eq_or_ne i j with rfl | hi
    · rw [Function.update_self]
      split_ifs
      exacts [hp, M.row_law i y]
    · rw [Function.update_of_ne hi]
      exact M.row_law i y
  acyclic := by
    obtain ⟨rank, hrank⟩ := M.exists_rank
    refine acyclic_of_groups {i | M.Reaches j i} rank rank (fun k hk => ?_) fun k hk => ?_
    · have hkj : k ≠ j := fun eq => hk (eq ▸ .refl)
      rw [Function.update_of_ne hkj]
      exact (M.dependsOn_row k).mono fun i hi =>
        ⟨M.causeClosed_not_reaches j k hk i hi, hrank i k hi⟩
    · rcases eq_or_ne k j with rfl | hkj
      · rw [Function.update_self]
        intro y y' same
        have agree (i : ι) (hi : ¬ M.Reaches k i) : y i = y' i := same i fun hr => absurd hr hi
        have : M.SameSituation k x y ↔ M.SameSituation k x y' :=
          forall₂_congr fun i hi => by rw [agree i hi]
        simp only [this, SameSituation.row_eq (M := M) (j := k) (x := y') (y := y) agree]
      · rw [Function.update_of_ne hkj]
        exact (M.dependsOn_row k).mono fun i hi _ => hrank i k hi

end Build

end TableSystem

open TableSystem

/-! ### Mixed models stay close -/

variable [Fintype ι] [∀ i, DecidableEq (A i)] {H : Set ((∀ i, A i) → ℝ)}
  {M N : TableSystem ι A} {η : ℝ}

/-- **Mixed models stay close.** If the behaviour of `M` and `N` agrees up to `η`, so does the
behaviour of `M` and of every model with tables of `M` for a set of variables that contains its
causes, and tables of `N` for all others. -/
theorem Close.mix (hclose : Close η H M N) (U : Finset ι) (hU : M.CauseClosed U) :
    Close η H M (M.mix N U hU) := by
  intro h hh s
  rcases isEmpty_or_nonempty (∀ i, A i) with hA | hA
  · rw [meanThrough_of_isEmpty, meanThrough_of_isEmpty, sub_zero, abs_zero]
    exact (abs_nonneg _).trans (hclose h hh s)
  refine M.maps_induction hU
    (P := fun s => |M.meanThrough h s - (M.mix N U hU).meanThrough h s| ≤ η)
    (fun s x hs => ?_) (fun s x l hl _ hs ih => ?_) s
  · have same : (M.mix N U hU).meanThrough h s = N.meanThrough h s :=
      meanThrough_congr (fun i => by
        by_cases hi : i ∈ U
        · exact .inr ⟨x i, hs i hi⟩
        · exact .inl (by rw [mix_row, ite_eq_right hi])) h
    rw [same]
    exact hclose h hh s
  · have row : (M.mix N U hU).row l = M.row l := by rw [mix_row, ite_eq_left (mem_coe.1 hl)]
    rw [M.meanThrough_eq h hs, (M.mix N U hU).meanThrough_eq h fun i hi =>
      hs i ((arrow_congr row).1 hi), row, ← expectation_sub]
    exact abs_expectation_le_of_abs_le (M.row_law l x) fun a => ih (s l a)

end ChoicesCausalModels.Causal.WorldModels
