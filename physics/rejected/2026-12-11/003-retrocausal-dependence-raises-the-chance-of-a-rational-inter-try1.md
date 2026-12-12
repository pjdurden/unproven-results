# Retrocausal dependence raises the chance of a rational-interval hidden-state event

- Hypothesis: #3 Retrocausality ([file](../../hypotheses/003-retrocausality.md), [Lean](../../formal/H003.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [003-retrocausal-dependence-raises-the-chance-of-a-rational-inter-try1.lean](003-retrocausal-dependence-raises-the-chance-of-a-rational-inter-try1.lean)

## Result
In any World where Result holds, there are three things: two settings for one wing, a fixed setting on the other wing, and an open interval (p, q) with rational endpoints. The set of complete pasts on which switching the first wing's setting strictly raises the probability that the hidden state lies in (p, q) has nonzero probability. The same holds with the roles of the wings swapped. Put simply, a future setting choice measurably increases the chance of one concrete yes/no question about the hidden state: "is λ between p and q?" There are countably many such questions, and one of them always suffices.

## How it follows from the hypothesis
1. The hypothesis supplies settings for which `hidden a b o ≠ hidden a' b o` on a non-null set of pasts (or the same with the B setting varied).
2. Suppose the opposite: for every pair of rationals p, q, both strict-inequality sets `{o | κ o (p,q) < η o (p,q)}` and `{o | η o (p,q) < κ o (p,q)}` are null. Rewrite each null set as an almost-everywhere statement (`ae_iff`). By antisymmetry, `κ o (p,q) = η o (p,q)` for almost every o.
3. ℚ × ℚ is countable, so the quantifier over (p, q) can move inside the almost-everywhere statement (`ae_all_iff`, used twice). For almost every past o, the two hidden-state laws then agree on every rational open interval.
4. Each `κ o` is a probability measure (Markov kernel), so it is locally finite. Mathlib's `Real.measure_ext_Ioo_rat` then says the two laws are equal. So `κ o = η o` almost everywhere, which contradicts step 1.
5. The disjunction in step 2 tells us which direction of the inequality has positive measure. Swapping the order of the two settings turns either case into a strict increase, which gives Result.
6. Converse: if the "raised chance" set has positive measure, the laws cannot agree almost everywhere. That is because the set lies inside `{o | κ o ≠ η o}`. So Result and the hypothesis are equivalent.

## Why the hypothesis is needed
Take the world `mkW` where every setting gives the same hidden-state law, the Dirac measure at 0. For every interval, the set of pasts where one setting gives a strictly larger chance than another is empty, so it has measure zero. Result fails there, and nothing in the World axioms rules this out. The proof also gives the converse, so Result holds exactly when retrocausal dependence is present.

```lean
open MeasureTheory ProbabilityTheory

/-- Some future setting change strictly raises, on a non-null set of complete pasts,
the chance that the hidden state lies in a rational open interval. -/
def Result (w : World) : Prop :=
  (∃ (a a' : Fin w.sA) (b : Fin w.sB) (p q : ℚ),
      w.past {o | w.hidden a b o (Set.Ioo (p : ℝ) q) < w.hidden a' b o (Set.Ioo (p : ℝ) q)} ≠ 0) ∨
  (∃ (a : Fin w.sA) (b b' : Fin w.sB) (p q : ℚ),
      w.past {o | w.hidden a b o (Set.Ioo (p : ℝ) q) < w.hidden a b' o (Set.Ioo (p : ℝ) q)} ≠ 0)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English matches the Lean `Result`. It says there are two settings on one wing, a fixed setting on the other wing, and rational p, q such that the set of pasts where the chance of the interval (p, q) strictly increases is non-null. It also covers the mirrored disjunct. Two small caveats. First, the claim that a setting "measurably increases the chance" reads the abstract kernel `hidden a b` as the physical law of the hidden state. That reading comes from the `World` modelling and Result itself does not state it. Second, the converse ("Result exactly when retrocausal dependence is present") goes beyond Result. It is stated as a fact about the proof, though, and is true. Neither caveat is an overclaim about what Result says.
- **FROM_WILD:** NO. The Hypothesis → Result step is pure measure theory. Two probability kernels differ on a non-null set if and only if, for some rational interval, one kernel gives it strictly more mass than the other on a non-null set. The argument is: rational open intervals form a countable π-system that generates the Borel σ-algebra, apply `ae_all_iff` over ℚ×ℚ, then use `Real.measure_ext_Ioo_rat`. No physics is used anywhere:
  - `Precedes`, `Spacelike`, Born rule, `agrees`, `LocallyCausal` and `FreeSettings` all play no part.
  - Nothing ties `hidden` being indexed by settings to the measurements lying in the future of `hiddenAt`. "Retrocausality" here is just the formal fact that a kernel depends on an index.
  - The same theorem would hold for any family of Markov kernels on ℝ indexed by anything.

  Result is a restatement of the Hypothesis: the claim itself admits the two are equivalent. It adds nothing about Bell correlations, Lorentz invariance or Price's argument.
- **NOVELTY:** This is the standard uniqueness result for measures that agree on a π-system, applied to rational intervals. It is in Mathlib as `Real.measure_ext_Ioo_rat`, and the step to "almost everywhere" is the routine countable-intersection argument. I searched for "measures on ℝ determined by rational open intervals, π-system uniqueness, kernels a.e."; it turned up the standard textbook results and nothing new.
- **Verdict:** Not worth keeping. It is a tautological reformulation with no physical content.

Sources:
- [Pi-system (Wikipedia)](https://en.wikipedia.org/wiki/Pi-system)
- [Uniqueness of measures extended from a π-system (PlanetMath)](https://planetmath.org/UniquenessOfMeasuresExtendedFromApisystem)
- [Dynkin π-λ notes (LSU)](https://www.math.lsu.edu/~sengupta/7360f09/DynkinPiLambda.pdf)
- [Carathéodory's extension theorem (Wikipedia)](https://en.wikipedia.org/wiki/Carath%C3%A9odory%27s_extension_theorem)
- [Price, arXiv:1002.0906](https://arxiv.org/abs/1002.0906)
