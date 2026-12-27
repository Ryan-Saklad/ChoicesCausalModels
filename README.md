# Which Causal Models Give the Same Choices?

Self-contained Lean 4 formalization of the full manuscript on causal world-model identifiability
from local interventions: three-graph behavioural collisions, silent-edit equivalence and unique
identifiability, path reversal via a third graph, the path test for positive influence, both minimum
measurement sets, non-accumulating stability with sharp factor $2$, arrow preservation, optimal
and low-regret revealed choices (for both known and unknown payoffs), binary logit comparisons
with and without observations, and the augmented-means record criterion.

## Mathematical Overview

Richens and Everitt (ICLR 2024, *Robust agents learn causal world models*) showed that an agent
achieving low regret across a rich family of local interventional shifts must implicitly encode a
causal model of its environment generically, while Angluin et al. (JMLR 2009) introduced post-draw
function injections, strong behavioural equivalence, test paths, and two-partition reductions for
acyclic probabilistic circuits. Building on those frameworks and the Math for AI Safety (MAIS-A2)
world-model agenda, we characterize equivalence from interventional means and optimal choices
under unsettled gains. We also give stability bounds for bounded regret and logit comparisons
under the conditions below. Competitors may have different acyclic graphs and zero-probability
assignments on the same finite alphabets.

1. **Example 1 (Two keys, `two_keys_collision`):** Three explicit strictly positive two-bit models
   with distinct minimal graphs ($X \to Y$, edgeless, and $Y \to X$, all row entries in
   $[1/10, 9/10]$) yield identical experimental means and identical policy regret across all mixed
   tasks under the two-key gain with no observations. This illustrates the collision of
   Sneiderman and its three-graph extension by Novikov with Codex.
2. **Theorem 2 (Equivalence by single-table changes, `same_behaviour_by_silent_edits` and
   `behaviour_determines_model`) and Corollary 3 (A reversal admits a third graph,
   `never_only_the_direction`):** Two finite acyclic causal models yield identical readout means
   under all per-variable maps if and only if one can be transformed into the other by one *silent
   edit* per variable (modifying a variable's conditional table only in situations where that
   variable has zero influence), in *any* effects-first topological order of the first model. When
   every variable has at least two values, a model is uniquely determined among all acyclic
   competitors if and only if every variable matters in every situation. Consequently, whenever two
   equivalent models have opposite reachability between distinct variables $i$ and $k$, some
   equivalent model has neither reachability relation.
3. **Theorem 6 (One state for the whole path, `path_test`):** A variable matters in a situation if
   and only if some state extending that situation admits a directed path (possibly of
   length $0$) of locally acting causal arrows to a variable that changes some readout at that
   same state.
4. **Theorem 7 (Minimum measurements, `local_signal_test` and `minimum_measurements`):** For full
   model identification, it suffices and is necessary that every situation of every variable
   extends to a state with either direct readout sensitivity or an acting outgoing arrow. Adding
   marginal indicators for a subset $S$ identifies a specified model $M$ if and only if $S$
   contains its required set of coordinates, and identifies every acyclic model uniformly if and
   only if $S$ contains all flat coordinates of the readout family.
5. **Theorem 8 (Stability and preservation of arrows, `errors_do_not_pile_up` and
   `strong_arrows_survive`) and Proposition 9 (Sharp factor, `factor_two_is_needed`):** If two
   models agree on all readout means within $\eta$, replacing tables one by one in any
   effects-first order moves each row in total variation by at most $2\eta / c$ where $c>0$ is the
   variable's influence just before replacement, without compounding across the number of
   variables (sharpening the binary common-path constant $4$ of Seinari Research Group, MAIS-O24
   Lemma 3.2, to constant $2$ uniformly over finite alphabets and conflicting causal orders).
   Every constant strictly below $2$ fails even on two Boolean variables in every ordering.
   The direct row bound at $j$ uses the original model $M$ when no parent of $j$ in $N$ is
   reachable from $j$ in $M$. Suppose every original arrow $i\to j$ has two states differing
   only at $i$, with positive influences $c,c'$ of $j$ in $M$ and total variation between
   the two rows of $j$ greater than $2\eta/c+2\eta/c'$. Then all original arrows survive in
   $N$ and the direct row bounds apply at every variable.
6. **Theorem 10 (Optimal and low-regret choices, `optimal_choices_show_means`,
   `good_choices_show_means`, and `agents_reveal_their_model`):** When seeing observed variables
   $O$ never settles the sign of the action gain $g$, two models share an optimal policy across
   mixed interventional tasks if and only if they agree on all record readout means (using the
   mixture-switching calibration of Richens and Everitt, Appendix C, and Anscombe and Aumann
   1963). With $\lvert g \rvert \le 1$ unsettled by margin $m > 0$, any shared policy with regret
   at most $\delta$ forces readout means to agree within $\eta=4(1 + 1/m)\delta$.
   Theorem 8 then applies with this $\eta$ under its stated conditions.
   (Example 11, *Changing the stakes*, is also proved in
   `ChoicesCausalModels/Causal/WorldModels/Examples/TwoKeys.lean`.)
7. **Theorem 12 (Calibration by a common policy, `unknown_payoff_exact` and
   `unknown_payoff_approximate`):** One-sided gains admit a universal constant optimizer. For
   unknown unsettled gains $g, g'$, a shared optimal policy exists if and only if $g$ is a
   positive multiple of $g'$ and the models agree on all record readout means for $g$.
   If both gains are bounded by one and unsettled by $m \in (0, 1]$ and the shared regret
   satisfies $\delta < m/2$, an explicit positive scale
   $c \in [C^{-1}, C]$ with $C = (1 + 2\delta)/(m - 2\delta)$ satisfies
   $\lvert g(x) - c g'(x) \rvert \le e=(1 + 1/m)(1 + \sqrt{C})^2 \delta$.
   For the common gain $g$, the transferred regret is at most $\delta_*=\max\{\delta,c\delta+e\}$.
   Readout means then agree within $4(1+1/m)\delta_*$ and Theorem 8 applies.
8. **Proposition 13 (No observations, `softmax_no_obs`), Example 14 (Why a record can hide its
   own probability, `softmax_pure_fails_with_obs`), Theorem 15 (Two anchors,
   `softmax_two_anchors`), and Corollary 16 (Which records identify the model?,
   `identifying_records`):** Under binary logit responses with positive inverse temperatures
   $\beta, \beta'$ and no observations ($O = \varnothing$), pure-profile probabilities identify
   $\beta g$ and the readout means. With observations ($O \neq \varnothing$), pure profiles
   alone can fail even on two independent bits. Under an anchor spread $\Delta > 0$ per full record,
   deterministic calibration and two equal-weight anchor mixtures per profile and completed
   record recover $\beta g$ and all augmented record means (payoff readouts and record probabilities).
   The known-parameter inversion comes from the MAIS-O29 report prepared for Dupuy, Proposition 2.1.
   For gains bounded by one in absolute value, inverse temperatures at most $B$, and probability
   errors at most $\varepsilon$, the scaled gains differ by at most $\gamma=4\cosh^2(B/2)\varepsilon$.
   The augmented means differ by at most $16\gamma/(\Delta\beta)$, improving to
   $8\gamma/(\Delta\beta)$ for common parameters. Augmented record means identify a specified model $M$ among all
   acyclic competitors if and only if $O$ contains every coordinate required for the payoff alone.

## Key Literature Context

- J. Richens and T. Everitt, *Robust agents learn causal world models*, ICLR 2024
  (arXiv:2402.10877).
- D. Angluin, J. Aspnes, J. Chen, D. Eisenstat, and L. Reyzin, *Learning acyclic probabilistic
  circuits using test paths*, J. Mach. Learn. Res. 10:1881-1911, 2009 (closest earlier framework
  for post-draw function injections, strong behavioural equivalence, test paths, and two-partition
  reductions; see also D. Angluin, J. Aspnes, J. Chen, and Y. Wu, J. Comput. Syst. Sci.
  75(1):60-77, 2009).
- Seinari Research Group (Talya and Sara), *MAIS-O23, MAIS-O24, MAIS-O27, MAIS-O29, and MAIS-O34
  proof notes* ([seinari-ai/mais-lean](https://github.com/seinari-ai/mais-lean), Math for AI Safety
  PR 105, 2026): independent Lean formalizations on binary margin classes, including
  non-accumulating one-sided quotient stability with constant $4$ on common binary chordless paths
  (MAIS-O24, Lemma 3.2), shared-policy equivalence (MAIS-O23, Theorem 1), regret asymptotics
  (MAIS-O27), Boltzmann query bounds (MAIS-O29), and two-variable identified sets (MAIS-O34).
- AI reports prepared for T. Dupuy, *MAIS-O23, MAIS-O27, and MAIS-O29*
  ([tdupu/maisi-verified](https://github.com/tdupu/maisi-verified), Math for AI Safety issue 98,
  2026): masking, binary nonidentifiability, regret-to-means bounds (MAIS-O23, Proposition 3),
  independence obstruction for pure Boltzmann queries (MAIS-O29, Proposition 6.6), and the
  equal-weight anchor construction for known-parameter Boltzmann inversion (MAIS-O29,
  Proposition 2.1).
- R. Sneiderman (Math for AI Safety issue 4, 2026), S. Novikov (Math for AI Safety issues 6-7,
  2026), and M. Brčić (Math for AI Safety issues 24 and 31, 2026): two-variable fibers,
  three-graph behavioural collisions, and noninjectivity of Boltzmann behaviour.
- L. Levine, *Math for AI safety: an invitation for mathematicians* (arXiv:2609.15289, 2026) and
  the Math for AI Safety research agenda
  [MAIS-A2](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A2/MAIS-A2.tex)
  (Questions and Problems 4.1, 4.2, 4.6, 4.8, and 5.2).
- J. M. Hendrickx, M. Gevers, and A. S. Bazanella (arXiv:1803.05885, 2018) and R. Vizuete and
  J. M. Hendrickx (arXiv:2405.07636v3, 2026): partial-node and sink measurement criteria in
  dynamical networks.
- F. J. Anscombe and R. J. Aumann, *A definition of subjective probability*, Ann. Math. Stat.
  34(1):199-205, 1963; D. McFadden, *Conditional logit analysis of qualitative choice behavior*,
  1974; A. Y. Ng and S. Russell (ICML 2000), D. Ramachandran and E. Amir (IJCAI 2007), K. Amin and
  S. Singh (arXiv:1601.06569, 2016), S. Armstrong and S. Mindermann (NeurIPS 2018), and
  J. M. V. Skalse et al. (PMLR 202, 2023).
- T. Everitt, R. Carey, E. D. Langlois, P. A. Ortega, and S. Legg, *Agent incentives: a causal
  perspective*, AAAI 2021, 35(13):11487-11495; J. Pearl, *Causality: Models, Reasoning, and
  Inference*, 2nd ed., Cambridge University Press, 2009.
- Adjacent subjective-causality and causal-decision-theory work: P. Schenone (arXiv:1812.07414v6,
  2024), J. Y. Halpern and E. Piermont (arXiv:2401.10937, 2024), A. Ellis and H. C. Thysen
  (arXiv:2106.05957v4, 2025), and M. Ceriscioli and K. Mohan (NeurIPS 2025).

## Verification

This repository is self-contained on Lean `v4.37.1` and Mathlib with no external third-party Lean
dependencies or vendored modules:

- [Challenge.lean](Challenge.lean) imports **only Mathlib** and states all nineteen principal
  theorems, propositions, corollaries, and examples (Example 1, Theorem 2, Corollary 3, Theorem 6,
  Theorem 7, Theorem 8, Proposition 9, Theorem 10, Theorem 12, Proposition 13, Example 14,
  Theorem 15, and Corollary 16 of the manuscript).
- [Solution.lean](Solution.lean) proves every statement in [comparator.json](comparator.json)
  using only the standard axioms `propext`, `Quot.sound`, and `Classical.choice`.

```sh
lake exe cache get
lake build
```

## Authorship and Licence

Ryan Saklad directed the work of Claude Opus 5.6, GPT 6.3 Astra, and Gemini 4 Neon, which produced
most of the arguments, Lean 4 proofs, and exposition.

Copyright 2026 Ryan Saklad. Apache License 2.0 (see `LICENSE`).
