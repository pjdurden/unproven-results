# Retrocausal dependence shows up as a setting-dependent frequency for one threshold question about the hidden state

- Hypothesis: #3 Retrocausality ([file](../../hypotheses/003-retrocausality.md), [Lean](../../formal/H003.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [003-retrocausal-dependence-shows-up-as-a-setting-dependent-frequ-try3.lean](003-retrocausal-dependence-shows-up-as-a-setting-dependent-frequ-try3.lean)

## Result
Take any World that satisfies the retrocausality hypothesis. Then a past-only experiment could, in principle, reveal a future setting. The World has:
- two values of one wing's setting, with the other setting held fixed,
- a rational threshold q, and
- a measurable set S of pasts with positive probability,

such that P(past ∈ S and hidden state < q) is strictly smaller under the first setting than under the second.

So the retrocausal influence is not buried in fine detail of the hidden-state law. Suppose an observer could read the past record and ask one yes/no question about the hidden state: "is λ below q?" That observer would see a strict frequency shift that depends on the future setting. If the World matches quantum statistics, the only thing that stops a signal to the past is that λ cannot be read.

## How it follows from the hypothesis
1. The hypothesis gives two setting pairs that differ on one wing only. Their hidden-state kernels K and K' disagree on a set of pasts with nonzero probability.
2. Two probability measures on ℝ are equal if they agree on every half-line (-∞, q) with q rational. These half-lines form a π-system that generates the Borel σ-algebra (`measure_eq_of_Iio_rat`).
3. ℚ is countable, so a countable intersection of almost-sure events is still almost sure (`ae_all_iff`). Together with steps 1 and 2, this means some single rational q already fails: K(o)(-∞,q) ≠ K'(o)(-∞,q) on a set of pasts with nonzero probability.
4. That set lies inside the union of {K < K'} and {K' < K} at threshold q. Both sets are measurable because kernels are measurable. So one of them, call it S, has positive probability. Swap the two settings if needed.
5. On S, one integrand is strictly below the other. That integrand is at most 1, so its integral over S is finite. Strict monotonicity of the integral over a set of positive measure then gives the strict inequality between the joint frequencies (`strict_on`, `shift_of_pos`).

## Why the hypothesis is needed
Take the World `mkW` in which every setting gives the same hidden-state law. There the two joint frequencies are equal for every q and every S. A strict inequality is impossible, so Result fails (`needs`). Result therefore follows only from the setting-dependence that the hypothesis asserts.

```lean
open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Restricting to a positive-probability set `S` of pasts and asking whether the hidden
state lies below the rational threshold `q`, the joint frequency under kernel `K` is
strictly smaller than under kernel `K'`. -/
def ThresholdShift (μ : Measure ℝ) (K K' : Kernel ℝ ℝ) : Prop :=
  ∃ (q : ℚ) (S : Set ℝ), MeasurableSet S ∧ 0 < μ S ∧
    ∫⁻ o in S, K o (Set.Iio (q : ℝ)) ∂μ < ∫⁻ o in S, K' o (Set.Iio (q : ℝ)) ∂μ

/-- Changing one future setting, other setting fixed, strictly shifts the frequency of
some threshold event about the hidden state on some positive-probability set of pasts. -/
def Result (w : World) : Prop :=
  (∃ (a a' : Fin w.sA) (b : Fin w.sB),
      ThresholdShift w.past (w.hidden a b) (w.hidden a' b)) ∨
  (∃ (a : Fin w.sA) (b b' : Fin w.sB),
      ThresholdShift w.past (w.hidden a b) (w.hidden a b'))
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH (No).** The formal Result is narrow. For one wing's setting, there is a rational q and a set S of pasts with positive measure such that ∫_S K(o)(−∞,q) dμ < ∫_S K′(o)(−∞,q) dμ. The English claim goes further in three ways:
  - It says "a past-only experiment could, in principle, reveal a future setting" and that "the only thing that stops a signal to the past is that λ cannot be read." The World structure has no observer, no readout of λ and no signalling model, so neither statement appears in Result.
  - It calls the integral "P(past ∈ S and hidden state < q) … under the first setting." But `hidden a b` is a counterfactual kernel ("were the settings set to a, b"). `choose` may be correlated with the past, so this quantity is not an observed frequency of any experiment in the model. Calling it a "frequency an observer would see" mixes up intervention with observation.
  - "If the World matches quantum statistics…" suggests that `agrees` plays a role. It doesn't: `agrees` is never used.
- **FROM_WILD (No).** Result is the Hypothesis restated in measure-theoretic terms. The only step is standard: two probability measures on ℝ that differ must differ on some rational half-line (−∞,q), because those half-lines form a countable generating π-system. Add countable additivity, measurability of kernels and strict monotonicity of the integral, and you are done. In fact the two statements are essentially equivalent. If the kernels are equal almost everywhere, every ThresholdShift integral is equal, so Result implies Hypothesis. Nothing about physics, retrocausality, Born statistics, causal order or spacelike separation enters. The hypothesis is used only through its defining inequality. The "needs" countermodel only shows that Result is not a tautology. It does not show that the wild content is doing any work.
- **NOVELTY (Known).** The mathematics is textbook: π-λ uniqueness of measures (Mathlib `measure_eq_of_Iio_rat`). Physically, setting-dependence of the hidden-variable distribution is the definition of retrocausal models: they violate Statistical Independence. The informal point that reading λ would allow signalling to the past has already been made in the literature, e.g. the paper titled "Knowledge of Quantum Hidden Variables Enables Backwards-In-Time Signaling" (I found it by title only and did not read the abstract). Leifer–Pusey and the SEP entry discuss why such signalling has to be blocked.
- **Searches:** one search on retrocausal hidden-variable dependence on future settings and signalling, Price/Wharton.
- **Verdict:** not worth keeping. It is a restatement of the hypothesis plus a standard measure-theory lemma, and the English oversells it.

Sources:
- [Knowledge of Quantum Hidden Variables Enables Backwards-In-Time Signaling (arXiv:1903.01349)](https://arxiv.org/pdf/1903.01349)
- [SEP: Retrocausality in Quantum Mechanics](https://plato.stanford.edu/archives/sum2026/entries/qm-retrocausality/)
- [Price & Wharton, Disentangling the Quantum World](https://ar5iv.arxiv.org/html/1508.01140)
- [Price & Wharton, Dispelling the Quantum Spooks](https://arxiv.org/pdf/1307.7744)
- [Phys.org on Leifer–Pusey retrocausality](https://phys.org/news/2017-07-physicists-retrocausal-quantum-theory-future.pdf)
- [Price, arXiv:1002.0906](https://arxiv.org/abs/1002.0906)
