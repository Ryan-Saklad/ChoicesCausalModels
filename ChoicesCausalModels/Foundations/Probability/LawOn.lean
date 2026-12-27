module

public import ChoicesCausalModels.Foundations.Probability.Coupling
public import ChoicesCausalModels.Foundations.Probability.Vector
public import Mathlib.Logic.Function.DependsOn

@[expose] public section

/-! # The law of some of the variables

Finitely many variables have finitely many values each, and `P` gives every assignment of values a
weight. `lawOn P S x` is the total weight of the assignments that agree with `x` on the variables in
`S`. If `P` is the law of the variables, this is the probability that the variables in `S` have
their values from `x`.

* It is the image of `P` under the restriction to `S` (`lawOn_eq_pushMass`), written as a function
  of a whole assignment. So laws of different sets of variables have the same type and can be
  compared without casts.
* A factor that depends only on the variables in `S` can be taken out (`lawOn_mul`). Here "depends
  only on" is Mathlib's `DependsOn`. Every function has a smallest set of variables on which it
  depends (`exists_smallest_dependsOn`).
* Exchanging the values of a variable outside `S` in pairs does not change the law on `S`
  (`lawOn_comp_update`). So weights that cancel in such pairs give the law zero
  (`lawOn_eq_zero`).
-/

namespace ChoicesCausalModels.Foundations.Probability

open Finset

universe u w

variable {ι : Type u} {A : ι → Type w}

/-! ### Functions of some of the variables -/

section DependsOn

variable {β : Type*} {f : (∀ i, A i) → β}

/-- A function that depends only on the variables in `S`, and also only on those in `S'`, depends
only on the variables that lie in both sets. -/
theorem dependsOn_inter {S S' : Set ι} (h : DependsOn f S) (h' : DependsOn f S') :
    DependsOn f (S ∩ S') := by
  classical
  intro v v' same
  rw [← h (x := S.piecewise v v') fun i hi => by simp [hi]]
  refine h' fun i hi => ?_
  by_cases hS : i ∈ S
  · simpa [hS] using same i ⟨hS, hi⟩
  · simp [hS]

/-- For every function of finitely many variables there is a smallest set of variables on which it
depends. -/
theorem exists_smallest_dependsOn [Finite ι] (f : (∀ i, A i) → β) :
    ∃ C : Finset ι, ∀ S : Finset ι, DependsOn f S ↔ C ⊆ S := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨C, hC, least⟩ := (univ.filter fun S : Finset ι => DependsOn f S).exists_min_image card
    ⟨univ, by simpa using dependsOn_univ f⟩
  rw [mem_filter_univ] at hC
  refine ⟨C, fun S => ⟨fun hS => ?_, fun h => hC.mono (by exact_mod_cast h)⟩⟩
  exact inter_eq_left.1 (eq_of_subset_of_card_le inter_subset_left
    (least _ (by simpa using dependsOn_inter hC hS)))

end DependsOn

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {P : (∀ i, A i) → ℝ} {S : Finset ι}

/-! ### The law of some of the variables -/

/-- The total weight under `P` of the assignments that agree with `x` on the variables in `S`. If `P`
is the law of the variables, this is the probability that the variables in `S` have their values from
`x`. -/
def lawOn (P : (∀ i, A i) → ℝ) (S : Finset ι) (x : ∀ i, A i) : ℝ :=
  ∑ v with ∀ i ∈ S, v i = x i, P v

/-- The law of the variables in `S` is the image of `P` under the restriction to `S`. -/
theorem lawOn_eq_pushMass (P : (∀ i, A i) → ℝ) (S : Finset ι) (x : ∀ i, A i) :
    lawOn P S x = pushMass S.restrict P (S.restrict x) := by
  rw [lawOn, sum_filter, pushMass]
  exact sum_congr rfl fun v _ => if_congr (by simp [funext_iff]) rfl rfl

/-- The law of the variables in `S` depends only on their values. -/
theorem dependsOn_lawOn (P : (∀ i, A i) → ℝ) (S : Finset ι) : DependsOn (lawOn P S) S := by
  intro x y same
  refine sum_congr (filter_congr fun v _ => forall₂_congr fun i hi => ?_) fun _ _ => rfl
  rw [same i hi]

/-- If all assignments have positive probabilities, so have all values of the variables in `S`. -/
theorem lawOn_pos (h : IsFullSupport P) (S : Finset ι) (x : ∀ i, A i) : 0 < lawOn P S x :=
  sum_pos (fun v _ => h v) ⟨x, by simp⟩

/-- The law of all variables is the law of the population. -/
theorem lawOn_univ (P : (∀ i, A i) → ℝ) : lawOn P univ = P := by
  funext x
  have : univ.filter (fun v : ∀ i, A i => ∀ i ∈ univ, v i = x i) = {x} := by
    ext v
    simp [funext_iff]
  rw [lawOn, this, sum_singleton]

/-- With no variables, all probabilities are added. -/
theorem lawOn_empty (P : (∀ i, A i) → ℝ) (x : ∀ i, A i) : lawOn P ∅ x = ∑ v, P v := by
  simp [lawOn]

/-- A factor that depends only on the variables in `S` can be taken out of their law. -/
theorem lawOn_mul {f : (∀ i, A i) → ℝ} (hf : DependsOn f S) (P : (∀ i, A i) → ℝ) (x : ∀ i, A i) :
    lawOn (fun v => P v * f v) S x = lawOn P S x * f x := by
  rw [lawOn, lawOn, sum_mul]
  exact sum_congr rfl fun v hv => by rw [hf (x := v) (y := x) (mem_filter.1 hv).2]

/-- A constant factor can be taken out of every law. -/
theorem lawOn_mul_const (P : (∀ i, A i) → ℝ) (c : ℝ) (S : Finset ι) (x : ∀ i, A i) :
    lawOn (fun v => P v * c) S x = lawOn P S x * c :=
  (sum_mul _ _ _).symm

/-- The law of a sum of weights is the sum of the laws. -/
theorem lawOn_add (P P' : (∀ i, A i) → ℝ) (S : Finset ι) (x : ∀ i, A i) :
    lawOn (fun v => P v + P' v) S x = lawOn P S x + lawOn P' S x :=
  sum_add_distrib

/-- The probability that the variables in `S` have given values is at most one. -/
theorem lawOn_le_one (h : IsProbVec P) (S : Finset ι) (x : ∀ i, A i) : lawOn P S x ≤ 1 :=
  h.sum_le_one _

/-- **Exchanging values in pairs.** Let `f` exchange the values of a variable outside `S` in pairs.
If every assignment gets the weight of its partner, the law of the variables in `S` stays the
same. -/
theorem lawOn_comp_update {i : ι} (hi : i ∉ S) {f : A i → A i} (hf : Function.Involutive f)
    (P : (∀ i, A i) → ℝ) (x : ∀ i, A i) :
    lawOn (fun v => P (Function.update v i (f (v i)))) S x = lawOn P S x := by
  let partner (v : ∀ i, A i) := Function.update v i (f (v i))
  have twice (v : ∀ i, A i) : partner (partner v) = v := by simp [partner, hf (v i)]
  have stays {v : ∀ i, A i} (hv : v ∈ univ.filter fun v : ∀ i, A i => ∀ j ∈ S, v j = x j) :
      partner v ∈ univ.filter fun v : ∀ i, A i => ∀ j ∈ S, v j = x j :=
    mem_filter.2 ⟨mem_univ _, fun j hj =>
      (Function.update_of_ne (ne_of_mem_of_not_mem hj hi) _ _).trans ((mem_filter.1 hv).2 j hj)⟩
  exact sum_nbij' partner partner (fun _ => stays) (fun _ => stays) (fun v _ => twice v)
    (fun v _ => twice v) fun _ _ => rfl

/-- Let `f` exchange the values of a variable outside `S` in pairs. If the weights of partners
cancel, the law of the variables in `S` is zero. -/
theorem lawOn_eq_zero {i : ι} (hi : i ∉ S) {f : A i → A i} (hf : Function.Involutive f)
    {P : (∀ i, A i) → ℝ} (cancel : ∀ v, P (Function.update v i (f (v i))) = -P v)
    (x : ∀ i, A i) : lawOn P S x = 0 := by
  have := lawOn_comp_update hi hf P x
  simp only [cancel, lawOn, sum_neg_distrib] at this
  exact self_eq_neg.1 this.symm

end ChoicesCausalModels.Foundations.Probability
