# Retrocausal influence always appears as a one-directional shift in the chance that the hidden variable falls below a single rational threshold

- Hypothesis: #3 Retrocausality ([file](../../hypotheses/003-retrocausality.md), [Lean](../../formal/H003.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [003-retrocausal-influence-always-appears-as-a-one-directional-sh-try1.lean](003-retrocausal-influence-always-appears-as-a-one-directional-sh-try1.lean)

## Result
Hold the complete past fixed and suppose the hidden state depends on the future setting of one wing. Then there is a wing, two settings s and s' of that wing (with the other wing's setting held fixed) and one rational number q with this property: on a set of pasts with nonzero probability, the chance that the hidden variable lies below q is strictly larger under s' than under s.

So retrocausal dependence never needs a whole family of tests to detect. It always shows up as a directed shift in the answer to one yes/no question about the hidden state: "is λ < q?", where q comes from a countable list. You fix the direction of the shift in advance by choosing which setting to call s.

## How it follows from the hypothesis
1. The half-lines (-∞, q) with q rational are closed under intersection, because (-∞, q) ∩ (-∞, r) = (-∞, min q r). They also generate the Borel σ-algebra of ℝ (`Real.borel_eq_generateFrom_Iio_rat`). By π-λ uniqueness, two probability measures on ℝ that agree on every rational half-line are equal.
2. Take two kernels μ and ν from pasts to laws of the hidden variable. Suppose that for every rational q, two sets of pasts are null: the set where μ(o)(-∞,q) < ν(o)(-∞,q), and the set where the strict inequality goes the other way. Then by antisymmetry, for each q the two chances are equal almost surely.
3. ℚ is countable, so these countably many almost-sure statements combine into one: almost surely, μ(o) and ν(o) agree on every rational half-line. By step 1, μ(o) = ν(o) almost surely.
4. The hypothesis says that changing one setting while the other stays fixed does not leave the law of the hidden state almost surely unchanged. By steps 2 and 3, some rational q gives a non-null set of pasts with a strict inequality in one direction or the other. If the inequality is ">", swapping the names of the two settings turns it into "<", which is the Result.

## Why the hypothesis is needed
Without retrocausal dependence the Result fails. Take a world whose hidden-state kernel ignores the settings, such as the constant world from `notAlways`. For every past, the two chances being compared are then identical. The set where one is strictly smaller than the other is empty, so it has measure zero. The converse also holds: a threshold shift like this rules out almost-sure equality of the laws. So the Result is exactly as strong as the hypothesis, but states it in a much more concrete form.

```lean
open MeasureTheory ProbabilityTheory

/-- Chance, given the past `o`, that the hidden variable lies below the rational
threshold `q`, when the settings are `a` and `b`. -/
def belowChance (w : World) (a : Fin w.sA) (b : Fin w.sB) (q : ℚ) (o : ℝ) : ENNReal :=
  w.hidden a b o (Set.Iio (q : ℝ))

/-- Some single rational threshold question about the hidden state has its chance
strictly raised by switching one wing's future setting (other setting fixed),
on a non-null set of pasts. -/
def Result (w : World) : Prop :=
  (∃ (a a' : Fin w.sA) (b : Fin w.sB) (q : ℚ),
      w.past {o | belowChance w a b q o < belowChance w a' b q o} ≠ 0) ∨
  (∃ (a : Fin w.sA) (b b' : Fin w.sB) (q : ℚ),
      w.past {o | belowChance w a b q o < belowChance w a b' q o} ≠ 0)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The main English statement does match `Result`. It says there is a wing, settings s and s′ with the other wing's setting fixed, a rational q, and a non-null set of pasts on which the chance of λ < q is strictly larger under s′ (`belowChance … a < belowChance … a'`). The English then goes further than `Result`:
  - "Retrocausal dependence never needs a whole family of tests to detect" suggests the dependence could be detected. The hidden variable λ is never observed in this model, and `agrees` forces the observed statistics to equal the Born rule whatever the kernels are. Nothing here is a test.
  - "You fix the direction in advance" is misleading. q, the wing and the pair of settings all depend on the world, and the strict direction comes only from relabelling s and s′.
  - "The Result is exactly as strong as the hypothesis" refers to a converse that is never stated or proved in Lean. It is true, but it is not part of `Result`.
  These extra claims about detection make the match NO.
- **FROM_WILD.** `Result` uses only the conclusion of `Hypothesis`: two Markov kernels on ℝ are not equal almost everywhere. Every physical feature of the hypothesis plays no part: Minkowski events, timelike or spacelike ordering, the Born rule (`agrees`), freedom or superdeterminism of settings, and "future" settings. The step from kernels that differ almost everywhere to one rational threshold with a strict inequality on a non-null set is standard measure theory: π-λ uniqueness on the generator {Iio q : q ∈ ℚ}, plus a countable union of null sets. The same lemma would hold for any pair of kernels from ℝ to ℝ. In fact `Result` is equivalent to `Hypothesis` (the "converse" the English mentions), so it is a measure-theoretic restatement, not a consequence of retrocausality. It tells us nothing about Bell correlations, Lorentz invariance or locality.
- **NOVELTY.** The mathematics is textbook: a probability measure on ℝ is determined by its CDF at rational points (Mathlib `Real.borel_eq_generateFrom_Iio_rat` and the π-λ ext lemmas). I ran one search on retrocausal hidden-variable models (Price/Wharton). It found no paper stating this exact rational-threshold reformulation, which is unsurprising since it is a routine lemma. The physics literature on the hypothesis is the Price/Wharton line and its critics (Corry; Wood–Spekkens on fine-tuning). None of it would treat this as a result.
- **Verdict.** Don't keep it. It is a correct but trivial reformulation of the hypothesis, the "detection" framing oversells it, and nothing in it is specific to retrocausality.

Sources:
- [Price, arXiv:1002.0906](https://www.arxiv.org/pdf/1002.0906v3)
- [Price & Wharton, arXiv:1510.06712](https://arxiv.org/pdf/1510.06712.pdf)
- [Price & Wharton, arXiv:2406.04571](https://pdf.arxiv.org/pdf/2406.04571)
- [Corry, Retrocausal Models for EPR](https://philarchive.org/archive/CORRMF-2)
- [Wood & Spekkens, arXiv:1208.4119](https://arxiv.org/pdf/1208.4119)
- [arXiv:2501.11064](https://pdf.arxiv.org/pdf/2501.11064)
