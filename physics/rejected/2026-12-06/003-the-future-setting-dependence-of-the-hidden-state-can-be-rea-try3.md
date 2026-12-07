# The future-setting dependence of the hidden state can be read off a rational threshold

- Hypothesis: #3 Retrocausality ([file](../../hypotheses/003-retrocausality.md), [Lean](../../formal/H003.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [003-the-future-setting-dependence-of-the-hidden-state-can-be-rea-try3.lean](003-the-future-setting-dependence-of-the-hidden-state-can-be-rea-try3.lean)

## Result
Suppose a world shows retrocausal dependence. Then there is a wing, a fixed setting on the other wing, two settings of the first wing, a rational number q, and a set of pasts with nonzero probability, such that on that set the second setting gives a strictly larger chance than the first that the hidden variable lies below q.

So the dependence on a future setting already shows up in one yes/no question about the hidden state ("is λ < q?"), with q rational, and the change goes in a definite direction on a non-null set of pasts. In general, two hidden-state laws could differ only in fine structure, such as higher moments. The result says that a single cut at a rational point, taken from a countable family, still detects the difference. The converse also holds, so this is an exact characterisation of the hypothesis.

## How it follows from the hypothesis
1. The hypothesis gives a wing with two settings (say a and a′, with the other setting b fixed) whose hidden-state laws `hidden a b o` and `hidden a′ b o` are not almost surely equal over pasts.
2. Lemma `measure_eq_of_Iio_rat`: two probability measures on ℝ that agree on every half-line (-∞, q) with q rational are equal. These half-lines form a π-system that generates the Borel σ-algebra, and the two measures have the same total mass, so uniqueness of extension applies.
3. Lemma `exists_rat_threshold`: suppose that for every rational q, the chances of "λ < q" agreed for almost every past. There are only countably many rationals, so almost every past would have agreement for all q at once (`ae_all_iff`). Step 2 would then make the two kernels almost surely equal, which contradicts step 1. So for some rational q, the threshold chances are not almost surely equal.
4. Lemma `split_ne`: if two functions are not almost surely equal, the set where they differ is non-null. That set is covered by {f < g} ∪ {g < f}, and a union of two null sets is null, so one of the two pieces is non-null.
5. If the non-null piece is {g < f}, swap the two settings. Either way, the settings are now ordered so that the second strictly raises the chance of λ < q on a non-null set of pasts. The other branch of the hypothesis (a change in wing B's setting) works the same way.
6. Converse (`reverse`): if a threshold chance strictly increases on a non-null set of pasts, the two kernels cannot be almost surely equal.

## Why the hypothesis is needed
Take the world from `notAlways`, where every setting gives the same hidden-state law (a point mass at 0). There, every set {o | P_a(λ<q) < P_a′(λ<q)} is empty because the two sides are identical. So it has probability zero, and Result fails. More generally, `reverse` shows that Result is equivalent to the hypothesis, so no world without retrocausal dependence satisfies it.

```lean
open MeasureTheory ProbabilityTheory

/-- For some wing, some fixed setting of the other wing, two settings of the first wing
and a rational threshold `q`, switching from the first setting to the second strictly
raises the chance that the hidden variable lies below `q`, on a non-null set of pasts. -/
def Result (w : World) : Prop :=
  (∃ (a a' : Fin w.sA) (b : Fin w.sB) (q : ℚ),
      w.past {o | w.hidden a b o (Set.Iio (q : ℝ)) < w.hidden a' b o (Set.Iio (q : ℝ))} ≠ 0) ∨
  (∃ (a : Fin w.sA) (b b' : Fin w.sB) (q : ℚ),
      w.past {o | w.hidden a b o (Set.Iio (q : ℝ)) < w.hidden a b' o (Set.Iio (q : ℝ))} ≠ 0)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The main English claim says what `Result` says: there is a wing, a fixed setting on the other wing, an ordered pair of settings, and a rational q, such that the chance that the hidden variable lies below q strictly rises on a set of pasts with nonzero probability. The text also says "the converse also holds, so this is an exact characterisation." That claim is not part of `Result`. It is presented as a separate side lemma (`reverse`), and it is trivially true, so I don't count it against the match. "Retrocausal dependence" is used as shorthand for `Hypothesis`, which is fine.
- **From the wild part: NO.** None of the physics is used. Minkowski causal order, spacelike separation, Born agreement, local causality, free settings and the quantum state all play no part in the proof. The only fact taken from `Hypothesis` is that two Markov kernels ℝ → ℝ are not almost surely equal. From there, `Result` follows by standard measure theory:
  - Probability measures on ℝ are determined by the countable π-system of half-lines (−∞, q) with q rational.
  - `ae_all_iff` lets you swap "almost every past" with "every rational q," because the rationals are countable.
  - If two functions are not almost surely equal, one of {f < g} or {g < f} has nonzero measure.
  
  `Result` is therefore equivalent to `Hypothesis` by known mathematics. It is a restatement of "the kernels differ" in terms of rational distribution-function values, with a relabelling to fix the direction. It says nothing new about retrocausality, Bell correlations or Lorentz invariance. The physics claim stays exactly as untestable as before.
- **Novelty: KNOWN.** It is a textbook fact that a distribution on ℝ is determined by its distribution function at rational points (π-λ / Dynkin uniqueness). Applying it to kernels, with almost-sure equality over pasts, is a routine countable-intersection argument. Nothing here is specific to Price's retrocausality paper (arXiv:1002.0906).
- **Verdict:** not worth keeping. It is a measure-theoretic tautology dressed in physics vocabulary.

Sources:
- [Pi-system (Wikipedia)](https://en.wikipedia.org/wiki/Pi-system)
- [MA40042 Measure Theory notes (Aldridge)](https://mpaldridge.github.io/assets/pdf/ma40042-notes-08.pdf)
- [Probability Tidbits 3 – Pi Systems](https://oneraynyday.github.io/math/2022/08/23/Pi-Systems)
- [A note on Carathéodory's Extension Theorem](https://arxiv.org/pdf/1103.6166)
