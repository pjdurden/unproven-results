# A retrocausal setting dependence always shows up as a fixed-margin shift in the chance of a rational window

- Hypothesis: #3 Retrocausality ([file](../../hypotheses/003-retrocausality.md), [Lean](../../formal/H003.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [003-a-retrocausal-setting-dependence-always-shows-up-as-a-fixed-try3.lean](003-a-retrocausal-setting-dependence-always-shows-up-as-a-fixed-try3.lean)

## Result
Take any hidden-state account of a two-wing experiment. Suppose some future measurement setting changes the law of the hidden state on a set of pasts that is not null, with the past and the other setting held fixed. Then a concrete witness exists that needs only finite resolution and finite precision. It consists of:

- one change of one wing's setting: either a to a' with b fixed, or b to b' with a fixed;
- one window of hidden-state values (p, q) with rational endpoints;
- one margin 1/n.

For this witness, the following set of pasts has strictly positive probability: the pasts on which the new setting raises the chance that the hidden state falls in the window by at least 1/n compared with the old setting.

So the retrocausal influence never has to appear only as a change in the full law of the hidden variable. A detector that only reports whether λ lies in one rational window will pick it up, in a fixed direction, with a uniform gap, on a positive fraction of runs.

Two further facts are proved:
- Converse: such a witness forces the hidden law to change.
- In a world where the hidden law does not depend on the settings, no such witness exists.

## How it follows from the hypothesis
1. (`key`) Suppose no witness exists in either direction. Then for each window (p, q) and each n, the set of pasts where the chance under one setting beats the chance under the other by at least 1/n is null. This gives two almost-sure statements for each (p, q, n), one for each order (`ae_iff`).
2. The triples (p, q, n) in ℚ × ℚ × ℕ are countable. So outside one null set of pasts, all these statements hold at once (`ae_all_iff`, applied three times).
3. Fix such a past and a window, and call the two chances x and y. If x < y, there is an n with 1/n < y - x (`ENNReal.exists_inv_nat_lt`). Then x + 1/n ≤ x + (y - x) = y, which contradicts step 2. The case y < x is the same with the roles swapped. So x = y for every rational window.
4. The hidden laws are probability measures because the hidden kernel is Markov, so they are locally finite. Two such measures on ℝ that agree on all rational open intervals are equal (`Real.measure_ext_Ioo_rat`). So the two laws agree for almost every past, which contradicts the hypothesis.
5. (`main`) Apply `key` to whichever disjunct of the hypothesis holds. If the witness comes out in the reverse direction, swap the two settings.

## Why the hypothesis is needed
Take the world `mkW` in which every setting gives the same hidden law, δ₀. For any proposed witness, the set of pasts is {o | x + 1/n ≤ x}. Here x ≤ 1 is finite and 1/n ≠ 0, so the set is empty and has probability 0. The Result therefore fails in this world (`needs`). Also, a witness rules out almost-sure equality of the two laws, so the Result implies the hypothesis (`reverse`).

```lean
open MeasureTheory ProbabilityTheory

/-- On a set of pasts of positive probability, the chance that the hidden state lies in the
rational window `(p, q)` is at least `1/n` larger under law `ν` than under law `μ`. -/
def ShiftWitness (P : Measure ℝ) (μ ν : ℝ → Measure ℝ) : Prop :=
  ∃ (p q : ℚ) (n : ℕ),
    0 < P {o : ℝ | μ o (Set.Ioo (p : ℝ) q) + ((n : ENNReal))⁻¹ ≤ ν o (Set.Ioo (p : ℝ) q)}

/-- Changing one wing's setting (the other fixed) raises the chance of some rational window
of hidden-state values by a fixed margin on a non-null set of pasts. -/
def Result (w : World) : Prop :=
  (∃ (a a' : Fin w.sA) (b : Fin w.sB),
      ShiftWitness w.past (fun o => w.hidden a b o) (fun o => w.hidden a' b o)) ∨
  (∃ (a : Fin w.sA) (b b' : Fin w.sB),
      ShiftWitness w.past (fun o => w.hidden a b o) (fun o => w.hidden a b' o))
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: Reject. Strip away the physics names and the Result is a measure-theory lemma. Take two kernels ℝ → Prob(ℝ) that are not equal for almost every input. Then some rational window (p, q), some margin 1/n and some set of inputs with positive probability witness the difference. The proof only uses: (i) countably many (p, q, n), handled with `ae_all_iff`; (ii) the Archimedean property in ENNReal; (iii) two locally finite measures on ℝ that agree on rational open intervals are equal (`Real.measure_ext_Ioo_rat`, the π-λ uniqueness theorem).

FROM_WILD: None of this uses anything about retrocausality. The proof never touches Minkowski events, `Precedes`, `Spacelike`, the Born rule, the `agrees` constraint, `choose`, `respond`, or the fact that the kernels are indexed by future settings. Index the kernels by anything at all and the same lemma holds. The hypothesis is just "two kernels differ on a non-null set", which only the label makes "wild". The converse (`reverse`) and the setting-independent counterexample (`needs`) are trivial. In effect the Result restates the Hypothesis in a countable form. It says nothing new about Bell correlations, Lorentz invariance, or anything you could test.

MATCH: The English goes beyond the Result in two ways:
- It says "a detector that only reports whether λ lies in one rational window will pick it up … on a positive fraction of runs." The Result is about *chances given the past* (kernel values) on a set of pasts with positive `past` measure. It says nothing about single-run detection. In this model λ is hidden and the past cannot be observed, so you cannot condition on that set of pasts in an experiment.
- It describes the "converse" and "needs" facts as proved. They are not part of `Result`.

The 1/n margin is also nothing physical. It is just how the positivity argument is written down.

NOVELTY: This is the standard uniqueness of measures from a π-system (two σ-finite measures that agree on a generating π-system are equal), plus countable-intersection bookkeeping. I didn't find a source stating the rational-endpoint case word for word; that step follows directly because rational-endpoint intervals are themselves closed under intersection. Sources: [Pi-system (Wikipedia)](https://en.wikipedia.org/wiki/Pi-system), [PlanetMath: uniqueness of measures extended from a π-system](https://planetmath.org/UniquenessOfMeasuresExtendedFromAPiSystem), [MA40042 Measure Theory notes](https://mpaldridge.github.io/assets/pdf/ma40042-notes-08.pdf), [LSU Dynkin π-λ notes (rational-endpoint intervals)](https://www.math.lsu.edu/~sengupta/7360f09/DynkinPiLambda.pdf), [alexyfu notes on σ-finite uniqueness](https://alexyfu.github.io/2023-01-07.pdf). For the physics claim the hypothesis comes from, see Price, [arXiv:1002.0906](https://arxiv.org/abs/1002.0906).
