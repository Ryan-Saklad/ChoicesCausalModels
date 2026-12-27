module

public import ChoicesCausalModels.Causal.WorldModels.MeasurementsStatement
public import ChoicesCausalModels.Causal.WorldModels.PathTest

@[expose] public section

/-! # The least set of extra measurements

The model is an acyclic system of finite probability tables. Arbitrary local map
experiments are available. The argument uses the statewise path test and its
one-arrow implication. In particular a parent may be invisible in a single
situation even if it has children in the graph.

Related measurement criteria include Vizuete and Hendrickx, *Nonlinear Network
Identifiability with Full Excitations* (arXiv:2405.07636, Theorem 1), for additive
dynamics on a DAG. Here the arrows and the direct readouts can depend on the state.
For the intervention framework see Richens and Everitt, *Robust agents learn causal
world models* (ICLR 2024), and Angluin et al., *Learning acyclic probabilistic circuits
using test paths* (JMLR 2009, §8).
-/

namespace ChoicesCausalModels.Causal.WorldModels

open TableSystem Finset
open ChoicesCausalModels.Foundations.Probability (isProbVec_dirac)

universe u v

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {A : ι → Type v} [∀ i, Fintype (A i)]
  [∀ i, DecidableEq (A i)] {H : Set ((∀ i, A i) → ℝ)} {S : Set ι}
  {M : TableSystem ι A} {j : ι} {x : ∀ i, A i}

/-- Looking only one arrow ahead suffices if the same test applies at all other
variables and situations. For a single variable the full path test can be needed. -/
theorem localSignalTest : LocalSignalTest := by
  intro ι _ _ A _ _ _ H M
  constructor
  · intro h j x
    obtain ⟨y, hxy, k, path, hs⟩ := (behaviour_determines_model_iff_paths H M).mp h j x
    refine ⟨y, hxy, ?_⟩
    rcases path.cases_head with rfl | ⟨l, hl, _⟩
    · exact Or.inl hs
    · exact Or.inr ⟨l, hl⟩
  · intro h
    apply (behaviourDeterminesModel H M).mpr
    obtain ⟨rank, hrank⟩ := M.exists_rank
    intro j
    induction hn : univ.sup rank - rank j using Nat.strong_induction_on generalizing j with
    | _ n ih =>
      intro x
      obtain ⟨y, hxy, hsignal⟩ := h j x
      apply hxy.matters
      rcases hsignal with ⟨h, hh, a, ha⟩ | ⟨k, hk⟩
      · exact matters_of_readout hh ha
      · have hlt := hrank j k ⟨y, hk⟩
        exact hk.matters (ih _ (by
          have : rank k ≤ univ.sup rank := le_sup (mem_univ k)
          omega) k rfl y)

/-- Readout families with precisely the added direct sensitivities S give the
same criterion, even if one family also contains joint measurements. -/
theorem identifies_iff_neededMarginals_subset [∀ i, Nontrivial (A i)]
    {G : Set ((∀ i, A i) → ℝ)}
    (hs : ∀ i y, SensitiveTo G i y ↔ SensitiveTo H i y ∨ i ∈ S) :
    (∀ N, Close 0 G M N → N = M) ↔ M.neededMarginals H ⊆ S := by
  rw [localSignalTest G M]
  constructor
  · rintro h i ⟨x, hx⟩
    obtain ⟨y, hxy, hsignal⟩ := h i x
    obtain ⟨hd, he⟩ := hx y hxy
    rcases hsignal with hg | ⟨k, hk⟩
    · exact ((hs i y).mp hg).resolve_left hd
    · exact (he k hk).elim
  · intro h i x
    by_contra hnone
    have hi : i ∈ M.neededMarginals H := by
      refine ⟨x, fun y hxy => ⟨fun hd => ?_, fun k hk => ?_⟩⟩
      · exact hnone ⟨y, hxy, Or.inl ((hs i y).mpr (Or.inl hd))⟩
      · exact hnone ⟨y, hxy, Or.inr ⟨k, hk⟩⟩
    exact hnone ⟨x, fun _ _ => rfl, Or.inl ((hs i x).mpr (Or.inr (h hi)))⟩

omit [∀ i, Fintype (A i)] in
/-- A measured coordinate changes the indicator of its current value. -/
private theorem sensitiveTo_indicator [Nontrivial (A j)]
    (h : readout (fun _ => 1) {j} x ∈ H) : SensitiveTo H j x := by
  obtain ⟨a, ha⟩ := exists_ne (x j)
  exact ⟨_, h, a, by simp [readout, Shows, ha]⟩

omit [∀ i, Fintype (A i)] in
/-- Measuring the marginals adds direct sensitivity exactly at the measured variables. -/
theorem sensitiveTo_measuredReadouts [∀ i, Nontrivial (A i)] :
    SensitiveTo (measuredReadouts H S) j x ↔ SensitiveTo H j x ∨ j ∈ S := by
  constructor
  · rintro ⟨h, hh, a, ha⟩
    rcases hh with hh | ⟨i, hi, w, rfl⟩
    · exact Or.inl ⟨h, hh, a, ha⟩
    · right
      by_contra hn
      have hij : i ≠ j := by rintro rfl; exact hn hi
      exact ha (by simp [readout, Shows, Function.update_of_ne hij])
  · rintro (⟨h, hh, a, ha⟩ | hj)
    · exact ⟨h, Or.inl hh, a, ha⟩
    · exact sensitiveTo_indicator (Or.inr ⟨j, hj, x, rfl⟩)

omit [Fintype ι] [∀ i, DecidableEq (A i)] in
/-- Every required coordinate has a slice on which all readouts are constant. -/
theorem TableSystem.neededMarginals_subset_flatCoordinates (M : TableSystem ι A)
    (H : Set ((∀ i, A i) → ℝ)) : M.neededMarginals H ⊆ flatCoordinates H := by
  rintro j ⟨x, h⟩
  exact ⟨x, (h x fun _ _ => rfl).1⟩

omit [Fintype ι] [∀ i, DecidableEq (A i)] in
/-- Every edgeless model requires all the coordinates with a flat slice. -/
theorem TableSystem.neededMarginals_of_no_arrows (M : TableSystem ι A)
    (hn : ∀ i k, ¬ M.Arrow i k) (H : Set ((∀ i, A i) → ℝ)) :
    M.neededMarginals H = flatCoordinates H := by
  apply Set.Subset.antisymm (M.neededMarginals_subset_flatCoordinates H)
  rintro j ⟨x, hx⟩
  refine ⟨x, fun y hxy => ⟨?_, fun k hk => hn j k ⟨y, hk⟩⟩⟩
  have ey (a : A j) : Function.update y j a = Function.update x j a := by
    funext i
    by_cases hi : i = j
    · subst i
      simp
    · rw [Function.update_of_ne hi, Function.update_of_ne hi]
      apply hxy
      intro hr
      rcases Relation.ReflTransGen.cases_head hr with hji | ⟨k, hk, _⟩
      · exact hi hji.symm
      · exact hn j k hk
  rintro ⟨h, hh, a, ha⟩
  apply ha
  rw [ey a]
  have eq (b : A j) : h (Function.update x j b) = h x := by
    by_contra hb
    exact hx ⟨h, hh, b, hb⟩
  rw [eq a, ← eq (y j), ← ey, Function.update_eq_self]

/-- Exact least measurement sets, for each specified model and uniformly over
the entire class of finite acyclic table systems. -/
theorem minimumMeasurements : MinimumMeasurements := by
  intro ι _ _ A _ _ _ H S
  have point (M : TableSystem ι A) :
      (∀ N, Close 0 (measuredReadouts H S) M N → N = M) ↔ M.neededMarginals H ⊆ S :=
    identifies_iff_neededMarginals_subset fun _ _ => sensitiveTo_measuredReadouts
  refine ⟨point, ?_, ?_⟩
  · intro h j hj
    obtain ⟨x, hx⟩ := hj
    let K : TableSystem ι A :=
      { row := fun i _ a => if a = x i then 1 else 0
        row_law := fun i _ => isProbVec_dirac (x i)
        acyclic := ⟨fun _ => ∅, ⟨fun _ => 0, by simp⟩, fun _ _ _ _ => rfl⟩ }
    have hn : ∀ i k, ¬ K.Arrow i k := by
      rintro i k ⟨y, a, ha⟩
      exact ha rfl
    have sub := (point K).mp (h K)
    rw [K.neededMarginals_of_no_arrows hn H] at sub
    exact sub ⟨x, hx⟩
  · intro h M
    exact (point M).mpr ((M.neededMarginals_subset_flatCoordinates H).trans h)

omit [∀ i, Fintype (A i)] in
/-- A masked record outside j is fixed while j varies. -/
private theorem readout_eq_of_not_mem {V : Finset ι} (hj : j ∉ V)
    {g : (∀ i, A i) → ℝ} {a : A j} (hg : g (Function.update x j a) = g x)
    (w : ∀ i, A i) :
    readout g V w (Function.update x j a) = readout g V w x := by
  have eq : Shows V w (Function.update x j a) ↔ Shows V w x := by
    have eqi (i : ι) (hi : i ∈ V) : Function.update x j a i = x i :=
      Function.update_of_ne (by rintro rfl; exact hj hi) _ _
    exact ⟨fun h i hi => (eqi i hi).symm.trans (h i hi),
      fun h i hi => (eqi i hi).trans (h i hi)⟩
  simp only [readout, eq, hg]

omit [∀ i, Fintype (A i)] in
/-- Record probabilities and record gains add exactly the observed coordinates
to the direct sensitivity of the payoff. -/
theorem sensitiveTo_readoutsPlus [∀ i, Nontrivial (A i)] {g : (∀ i, A i) → ℝ} {O : Finset ι} :
    SensitiveTo (readoutsPlus g O) j x ↔ SensitiveTo {g} j x ∨ j ∈ O := by
  constructor
  · rintro ⟨h, hh, a, ha⟩
    by_cases hj : j ∈ O
    · exact Or.inr hj
    left
    refine ⟨g, rfl, a, fun hg => ha ?_⟩
    rcases hh with ⟨V, hV, w, rfl⟩ | ⟨V, hV, w, rfl⟩
    · exact readout_eq_of_not_mem (fun h => hj (hV h)) hg w
    · exact readout_eq_of_not_mem (fun h => hj (hV h)) rfl w
  · rintro (⟨h, hh, a, ha⟩ | hj)
    · obtain rfl := Set.mem_singleton_iff.mp hh
      refine ⟨h, Or.inl ⟨∅, empty_subset O, x, ?_⟩, a, ha⟩
      funext z
      simp [readout, Shows]
    · exact sensitiveTo_indicator (Or.inr ⟨{j}, singleton_subset_iff.mpr hj, x, rfl⟩)

/-- For augmented record readouts the least set is determined by the payoff alone. -/
theorem identifyingRecords : IdentifyingRecords := by
  intro ι _ _ A _ _ _ g O M
  exact identifies_iff_neededMarginals_subset fun _ _ => sensitiveTo_readoutsPlus

end ChoicesCausalModels.Causal.WorldModels
