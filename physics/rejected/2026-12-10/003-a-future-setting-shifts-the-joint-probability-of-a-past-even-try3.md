# A future setting shifts the joint probability of a past event and a threshold event of the hidden state

- Hypothesis: #3 Retrocausality ([file](../../hypotheses/003-retrocausality.md), [Lean](../../formal/H003.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [003-a-future-setting-shifts-the-joint-probability-of-a-past-even-try3.lean](003-a-future-setting-shifts-the-joint-probability-of-a-past-even-try3.lean)

## Result
In any World that satisfies the hypothesis, some changes of a single wing's future setting can be detected by one concrete joint frequency. Specifically, there are:
- two settings of one wing, with the other wing's setting held fixed,
- a measurable set S of complete pasts,
- a rational threshold q,

such that this probability is strictly larger under one setting than under the other:

P(the past lies in S and the hidden variable is below q)

Here the probability is computed from the past distribution composed with the hidden-state kernel for each setting. An idealised observer who could record both the past and the hidden state would see the future setting in the statistics of a single yes/no event. No conditioning on a null set is needed, and nothing beyond one rational cut of the hidden variable is required.

## How it follows from the hypothesis
1. The hypothesis gives two settings, for example a, a' with b held fixed, for which the laws `hidden a b o` and `hidden a' b o` differ for a non-null set of pasts.
2. (`wild_ext_rat`) Two probability measures on ℝ that agree on every ray `Iio q` with q rational are equal. This holds because the rational rays form a π-system that generates the Borel σ-algebra, and the measures have equal total mass.
3. (`wild_exists_rat`) Assume, for contradiction, that for every rational q the probabilities `hidden a b o (Iio q)` and `hidden a' b o (Iio q)` agreed for almost every past. Because ℚ is countable, the exceptional null sets merge into one null set (`ae_all_iff`). Step 2 then makes the two kernels agree almost everywhere, which contradicts step 1. So some rational q gives a non-null set of pasts on which the two threshold probabilities differ.
4. (`wild_strict`) Let f and g be the two threshold probabilities as functions of the past. They are measurable (`Kernel.measurable_coe`) and bounded by 1. The set where f ≠ g splits into {f < g} and {g < f}. Both are measurable, and at least one has positive measure. Integrating over that set gives a strict inequality between the two integrals (`setLIntegral_strict_mono`). The integrals are finite because each is at most the measure of S.
5. If the strict inequality points the wrong way, swap the two settings. The B-wing case is identical.

## Why the hypothesis is needed
`needs` uses the world in which the hidden law is the same kernel for every setting. There, the two integrals in Result are literally the same expression for any S and q, so no strict inequality can hold. Result fails in that world. In every world, the only source of the strict gap is a setting-dependence of the hidden law that is non-null in the past, and that is exactly the retrocausal claim.

```lean
open MeasureTheory ProbabilityTheory

/-- Some switch of one wing's future setting strictly changes the joint probability
that the complete past lies in a measurable set `S` and the hidden variable lies
below a rational threshold `q`. -/
def Result (w : World) : Prop :=
  (∃ (a a' : Fin w.sA) (b : Fin w.sB) (S : Set ℝ) (q : ℚ), MeasurableSet S ∧
      ∫⁻ o in S, w.hidden a b o (Set.Iio (q : ℝ)) ∂w.past
        < ∫⁻ o in S, w.hidden a' b o (Set.Iio (q : ℝ)) ∂w.past) ∨
  (∃ (a : Fin w.sA) (b b' : Fin w.sB) (S : Set ℝ) (q : ℚ), MeasurableSet S ∧
      ∫⁻ o in S, w.hidden a b o (Set.Iio (q : ℝ)) ∂w.past
        < ∫⁻ o in S, w.hidden a b' o (Set.Iio (q : ℝ)) ∂w.past)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**Match.** The "Result" section of the English mostly matches the Lean. It goes too far in three places:
- **"An idealised observer … would see the future setting in the statistics."** This is false as stated. Result compares ∫_S hidden(a,b)(·)(Iio q) d(past) with the same integral at a′. Both are counterfactual, interventional quantities: the kernel's law if the settings *were* fixed at a or at a′. The `choose` weighting is left out. In a `World`, `choose` can be correlated with the past, and the model allows that. What an observer would actually record is the past-and-hidden-state frequency conditioned on the realised setting, which carries the weight `choose o (a,b)`. That weighting can create gaps where Result has none, or remove gaps that Result has. The observational reading only holds under `FreeSettings`, and Result does not assume it.
- **"In every world, the only source of the strict gap is … exactly the retrocausal claim."** This is the converse direction (Result → Hypothesis). It is not stated or proved. `needs` covers one hand-picked world only.
- **"Future setting."** Nothing in the Lean places the setting choice in the future of `hiddenAt`. `Precedes hiddenAt measA` places the *measurement event* there. `hidden a b` is just a family of kernels indexed by a label. Superdeterministic and common-cause readings fit the same formal structure.

**From the wild part.** Result is the Hypothesis with its measure theory unpacked, nothing more:
- Hypothesis says the kernels `hidden a b` and `hidden a′ b` differ on a non-null set of pasts.
- Result says the same kernels give different values of ∫_S κ(o)(Iio q) d(past) for some measurable S and rational q.

The two are equivalent by textbook facts. For Hypothesis → Result: the rational rays form a countable π-system that generates the Borel sets, `ae_all_iff` merges the countably many null sets, and strict monotonicity of the set integral finishes it. The converse is immediate: if the kernels agree almost everywhere, the integrals are equal.

None of the physics in `World` is used. The proof never touches the Lorentz causal structure (`Precedes`, `Spacelike`), the Born rule, `agrees` (agreement with quantum mechanics), `respond`, `choose`, `LocallyCausal` or the Bell setup. The theorem would hold unchanged for any measure on ℝ and any two Markov kernels ℝ → ℝ, so it says nothing about retrocausality. Weakening the Hypothesis to "two kernels differ a.e." gives the same Result. That makes the Result a restatement, not a consequence.

**Novelty.**
- The mathematical content is a standard uniqueness argument: Markov kernels into ℝ are determined almost everywhere by a countable generating π-system (Dynkin π-λ theorem plus a countable union of null sets). It appears in textbooks and in any treatment of uniqueness of regular conditional distributions.
- The physical idea, that in retrocausal models the hidden-variable distribution depends on future settings (Measurement Independence fails), is Price's own definition. It is not a derived result.
- Searches run: (1) Price 2010 and retrocausal setting dependence of hidden-variable distributions; (2) kernels being equal a.e. if and only if they agree on rational rays, via π-system arguments.

**Verdict:** not worth keeping. The Result is a tautological re-encoding of the Hypothesis, with an English gloss that suggests more physical meaning (something observable, something "future") than the formal statement has.

Sources:
- [Price, "Does Time-Symmetry Imply Retrocausality?" arXiv:1002.0906](https://arxiv.org/abs/1002.0906)
- [PhilSci archive copy](https://philsci-archive.pitt.edu/8879)
- [SEP: Retrocausality in Quantum Mechanics](https://plato.stanford.edu/archives/spr2026/entries/qm-retrocausality/)
- [arXiv:1607.07871, time symmetry without retrocausality](https://arxiv.org/pdf/1607.07871)
- [arXiv:2607.13391, kernel uniqueness via countable π-system](https://arxiv.org/pdf/2607.13391)
- [Wikipedia: Pi-system](https://en.wikipedia.org/wiki/Pi-system)
- [Wikipedia: Dynkin system](https://en.wikipedia.org/wiki/Dynkin_system)
