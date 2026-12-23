# Retrocausal dependence shows up as a finite shift in a threshold probability

- Hypothesis: #3 Retrocausality ([file](../../hypotheses/003-retrocausality.md), [Lean](../../formal/H003.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [003-retrocausal-dependence-shows-up-as-a-finite-shift-in-a-thres-try3.lean](003-retrocausal-dependence-shows-up-as-a-finite-shift-in-a-thres-try3.lean)

## Result
Take any hidden state account of a two-wing quantum experiment whose hidden state depends on a future setting. Then the dependence can be detected with one yes/no question about the hidden state. There is a wing, a pair of its settings, a setting on the other wing, a rational threshold r and a whole number n with this property: on a set of pasts of positive probability, switching that one future setting changes the chance that the hidden variable lies below r by at least 1/(n+1).

The hypothesis says only that two laws of the hidden state differ for a non-null set of pasts. That difference could be hidden in some odd Borel set, and it could be arbitrarily small from one past to the next. The result says the difference always appears in one fixed half-line event, with one fixed rational cutoff and one fixed margin, on a set of pasts of positive probability. That is a finite-precision signal that a single threshold detector could pick up. The converse also holds, so this signature is exactly what retrocausal dependence amounts to in this framework.

## How it follows from the hypothesis
1. (`eq_of_rat`) Two probability measures on ℝ are equal if they give the same mass to every half-line (-∞, q) with q rational. These half-lines form a π-system: two of them intersect in (-∞, min q q'). They generate the Borel σ-algebra, so the uniqueness theorem for finite measures applies.
2. (`key`, first part) Suppose that, for some rational r, every set where the two threshold chances differ by at least 1/(n+1) is null. The set where the chances differ at all is the countable union of these sets over n, so it is null too. Both chances are finite, so this means the two chances `K o (Iio r)` and `L o (Iio r)` agree almost surely.
3. (`key`, second part) There are only countably many rationals, so step 2 holding for every r gives one almost-sure set of pasts on which all rational threshold chances agree. By step 1, the two hidden-state laws are equal on that set. This contradicts the hypothesis applied to the wing whose setting matters.
4. (`main`) Applying steps 2 and 3 to whichever wing the hypothesis names gives the detectable threshold shift.
5. (`reverse`) If the laws agreed for almost every past, the difference in threshold chances would be 0 there, so no gap set could have positive probability. So the result implies the hypothesis back.

## Why the hypothesis is needed
In the world `mkW` where the hidden law is the same point mass whatever the settings, every gap set needs 1/(n+1) ≤ 0, so it is empty and has probability zero. Every structural field of `World` holds there: the light-cone placement, the agreement with Born statistics and so on. Yet no threshold shift exists. So the result is false without setting dependence. The theorem `reverse` shows it is in fact equivalent to it.

```lean
open MeasureTheory ProbabilityTheory

/-- Pasts on which the chance that the hidden variable lies below the rational
threshold `r` differs between the laws `K` and `L` by at least `1/(n+1)`. -/
def GapSet (K L : Kernel ℝ ℝ) (r : ℚ) (n : ℕ) : Set ℝ :=
  {o | (1 : ℝ) / ((n : ℝ) + 1) ≤
    |(K o (Set.Iio (r : ℝ))).toReal - (L o (Set.Iio (r : ℝ))).toReal|}

/-- A single rational threshold event and a single margin witness a difference
between `K` and `L` on a set of pasts of positive probability. -/
def Detectable (μ : Measure ℝ) (K L : Kernel ℝ ℝ) : Prop :=
  ∃ (r : ℚ) (n : ℕ), 0 < μ (GapSet K L r n)

/-- Changing one future setting, with the other held fixed, shifts the chance of a
rational threshold event for the hidden state by a fixed margin on a set of pasts
of positive probability. -/
def Result (w : World) : Prop :=
  (∃ (a a' : Fin w.sA) (b : Fin w.sB),
      Detectable w.past (w.hidden a b) (w.hidden a' b)) ∨
  (∃ (a : Fin w.sA) (b b' : Fin w.sB),
      Detectable w.past (w.hidden a b) (w.hidden a b'))
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The formal Result is narrow. It only says some rational threshold r and some margin 1/(n+1) give a gap set of positive `past`-measure, for the two kernels picked out by the setting change. The English goes further in three ways:
  - (a) It calls this "a finite-precision signal that a single threshold detector could pick up." Nothing in `World` makes the hidden variable or `past` observable. The hidden state is unobservable by construction, so nothing in the model can "detect" it.
  - (b) It says the dependence is "exactly what retrocausal dependence amounts to." That rests on a `reverse` theorem that is not part of Result. It also hides the fact that the equivalence is pure measure theory.
  - (c) It frames the kernel index (a, b) as real retrocausal dependence. The model never says what the index means physically. `hidden a b` is just a family of kernels indexed by settings, so the "retro" reading is all in the labels. Because of the physics claims, the answer is NO.
- **FROM_WILD.** The Result follows from a standard fact. Two Markov kernels on ℝ that differ on a non-null set of pasts must differ, with positive probability, on some rational half-line (−∞, q) by some margin 1/(n+1). The proof uses:
  - π-system uniqueness on the countable generating family {(−∞, q) : q ∈ ℚ};
  - countable unions of null sets being null;
  - continuity from below.
  
  None of the physics is used: not the light-cone placement, not the Born `agrees` field, not the settings or outcomes, not locality. The result would hold for any two kernels ℝ → ℝ and any probability measure. The hypothesis enters only as "kernels not a.e. equal", and the Result is equivalent to it (`reverse`). So the Result is a restatement of the hypothesis in a countably generated form, not a consequence of retrocausality. The `mkW` "necessity" example only shows that equal kernels have no gap, which is trivial.
- **NOVELTY.** This is textbook material. Measures are pinned down by their values on a generating π-system, and the half-lines (−∞, x] form one for the Borel sets of ℝ, so equal CDFs mean equal laws ([Pi-system, Wikipedia](https://en.wikipedia.org/wiki/Pi-system); [MA40042 Measure Theory notes](https://mpaldridge.github.io/assets/pdf/ma40042-notes-08.pdf); [Lecture notes: Probability with Measure](https://arxiv.org/pdf/2604.01685)). The rational-endpoint version and the countable a.e. argument follow directly. Searched: "probability measures on R equal if agree on half-lines rational π-system uniqueness kernels differ almost everywhere". The search found nothing specific to retrocausality, and none was expected, since the content is generic measure theory.
- **Verdict:** Not worth keeping. It is a known measure-theory fact restated in the language of the Price retrocausality hypothesis ([arXiv:1002.0906](https://arxiv.org/abs/1002.0906)), and it says nothing about Bell correlations or Lorentz invariance.
