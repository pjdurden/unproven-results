# Future settings change the probability of an event fixed before both measurements

- Hypothesis: #3 Retrocausality ([file](../../hypotheses/003-retrocausality.md), [Lean](../../formal/H003.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [003-future-settings-change-the-probability-of-an-event-fixed-bef-try1.lean](003-future-settings-change-the-probability-of-an-event-fixed-bef-try1.lean)

## Result

Take any hidden-state account of a two-wing experiment that satisfies the hypothesis. Then there is a measurable event about two things together: the complete past, and the hidden state at its spacetime location. The event is fully settled at a point in the causal past of both measurements. Yet its probability changes with the choice of the two settings, even though those settings are fixed only later, at the measurement events.

Formally: for some setting pairs (a, b) and (a', b') and some measurable S ⊆ ℝ × ℝ,
(past ⊗ hidden(a,b))(S) ≠ (past ⊗ hidden(a',b'))(S).
Here past ⊗ κ is the joint law of (past, hidden state), built from the law of the past and the kernel κ.

The hypothesis is stated in terms of conditional laws, one past at a time. This result shows it also forces the settings to show up in ordinary joint statistics of earlier quantities. Suppose an observer could sample the past together with the hidden state, both located before either measurement. That observer would see frequencies that depend on which settings are chosen afterwards. The converse also holds, so the Result and the hypothesis are equivalent.

## How it follows from the hypothesis

1. The hypothesis gives two setting pairs that differ in one wing only: either (a, b) and (a', b), or (a, b) and (a, b'). For these pairs, the two hidden-state kernels disagree on a set of pasts that is not null.
2. Lemma `imprint_of_not_ae`: assume instead that the two joint laws give every measurable S the same probability. Then, by measure extensionality (`Measure.ext`), the two joint laws on ℝ × ℝ are equal.
3. The past is a probability measure and the kernels are Markov, so all of them are finite. Also, ℝ is countably generated. Under these conditions, Mathlib's injectivity of the joint-law construction (`ae_eq_of_compProd_eq`) turns equal joint laws into kernels that agree for almost every past.
4. This contradicts step 1. So some measurable event S has different probabilities under the two setting pairs. The event lies in the causal past of both measurements, because `hiddenAt` precedes both `measA` and `measB`.
5. The converse (`reverse`): assume the hypothesis fails. Then changing one setting at a time changes the kernel only on a null set of pasts. Going from (a, b) to (a', b) and then to (a', b') shows that hidden(a,b) and hidden(a',b') agree for almost every past. `Measure.compProd_apply` and `lintegral_congr_ae` then give every measurable S the same probability under both joint laws.

## Why the hypothesis is needed

Consider the world from `notAlways`. There, the hidden-state kernel is the same point mass for every setting. So past ⊗ hidden(a,b) is the same measure for all a and b, and no event's probability depends on the settings. The Result fails in that world (`needs`). Together with `reverse`, this shows the Result holds exactly when the hypothesis holds.

```lean
/-- Some event, settled at the hidden-state location (before both measurements) and
concerning the complete past together with the hidden state, has a probability that
depends on which settings are chosen later. -/
def Result (w : World) : Prop :=
  ∃ (a a' : Fin w.sA) (b b' : Fin w.sB) (S : Set (ℝ × ℝ)), MeasurableSet S ∧
    (w.past.compProd (w.hidden a b)) S ≠ (w.past.compProd (w.hidden a' b')) S
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH fails.** The Lean `Result` only says that two joint measures past⊗hidden(a,b) and past⊗hidden(a',b') differ on some measurable S ⊆ ℝ×ℝ. The English claims more than that in three ways:
  - **Spacetime location.** The English says the event is "fully settled at a point in the causal past of both measurements". Lean never places S anywhere in spacetime. Only `hiddenAt` has a location, and the "complete past" is just a real number with no event attached. The step "S lies in the causal past" is never formalized.
  - **Observable frequencies.** The English says an observer sampling (past, hidden) "would see frequencies that depend on which settings are chosen afterwards". In the model, settings are drawn through `choose o`, so the frequencies an observer would actually see come from past ⊗ choose ⊗ hidden. Under that mixture the setting labels are random, not fixed. The Lean object is a counterfactual (interventional) law with the settings fixed by hand, not observed frequencies. When `choose` depends on the past, the interventional law and the observed one can differ.
  - **The equivalence claim.** The English asserts "the Result and the hypothesis are equivalent", and `reverse` and `needs` are cited for this. Lean checked only Hypothesis → Result, so the equivalence isn't covered by what was checked.
- **FROM_WILD fails.** The Hypothesis says the kernel `hidden a b` depends on the settings on a non-null set of pasts. The Result says the same kernel dependence shows up in the compProd measure. The step between them is pure measure theory: compProd is injective up to almost-everywhere equality for finite measures and countably generated spaces (`Measure.ext` plus `ae_eq_of_compProd_eq`). The proof never uses the retrocausal reading, Lorentz structure, the Born rule (`agrees`), locality or free settings. In fact, nothing in `World` forces `hidden a b` to mean anything physical, so the theorem is a restatement of the hypothesis in different measure-theoretic notation.
- **NOVELTY: known.** "In retrocausal models the distribution of λ (or of the past and λ together) depends on future settings" is the standard reading of retrocausality as a violation of measurement or statistical independence. It appears in Price's own framing, the SEP entry, Wharton & Argaman's review, and the Price–Norsen dialogue. Search used: "retrocausal models violate measurement independence hidden variable distribution depends on future settings Bell". One philsci paper argues the violation isn't necessary, but that doesn't make the Result new.
- **Verdict:** not worth keeping. It is a definitional restatement dressed up in spacetime language that the formal statement doesn't support.

Sources:
- [SEP: Retrocausality in Quantum Mechanics](https://plato.stanford.edu/ENTRIES/qm-retrocausality/)
- [Wharton & Argaman, Bell's theorem and locally mediated reformulations (PMC)](https://pmc.ncbi.nlm.nih.gov/articles/PMC7926661)
- [arXiv 2102.02392](https://arxiv.org/pdf/2102.02392.pdf)
- [arXiv 1803.06458 – local retrocausal model of Bell correlations](https://arxiv.org/pdf/1803.06458)
- [arXiv 2007.11903](https://arxiv.org/abs/2007.11903)
- [arXiv 1102.4467 – Relaxed Bell inequalities](https://arxiv.org/pdf/1102.4467)
- [Statistical independence and superdeterminism (PhilSci)](https://philsci-archive.pitt.edu/26764/1/Statistical_independence_and_superdeterminism.pdf)
- [arXiv 2101.05370](https://arxiv.org/pdf/2101.05370)
- [arXiv 2501.11064](https://pdf.arxiv.org/pdf/2501.11064)
- [arXiv 2107.04761](https://arxiv.org/pdf/2107.04761v3)
