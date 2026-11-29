# Retrocausality always shows up as a fixed, finite shift in the chance of one rational-interval event

- Hypothesis: #3 Retrocausality ([file](../../hypotheses/003-retrocausality.md), [Lean](../../formal/H003.lean))
- Date: 2026-11-29
- Status: REJECTED
- Lean: [003-retrocausality-always-shows-up-as-a-fixed-finite-shift-in-th-try3.lean](003-retrocausality-always-shows-up-as-a-fixed-finite-shift-in-th-try3.lean)

## Result
Suppose that in a World one future setting changes the law of the hidden state λ. Then a single finite test always witnesses this. There are:
- an open interval (q₁, q₂) with rational endpoints,
- a whole number n,
- a pair of settings of one wing (the other wing's setting held fixed),

such that, on a set of pasts of nonzero probability, choosing the second setting instead of the first raises the probability that λ lies in (q₁, q₂) by at least 1/(n+1).

The Hypothesis alone is weak. For each past, the two laws only have to differ somewhere. The place where they differ may change from past to past, and the difference may be arbitrarily small. The Result removes both freedoms. It gives one fixed yes/no question about λ, a sign for the change, and a minimum size for it, all on pasts of positive probability. The converse also holds, so the Result gives a countable, finite-resolution description of retrocausal dependence.

## How it follows from the hypothesis
1. (`gap`) If x < y in [0, ∞], then x + 1/(n+1) ≤ y for some n. This uses the positive gap y − x and `ENNReal.exists_inv_nat_lt`.
2. (`eq_of_no_gap`) Suppose neither x + 1/(n+1) ≤ y nor y + 1/(n+1) ≤ x holds for any n. Then x = y, by trichotomy and step 1.
3. (`key`) Take two families of finite measures μ_o and ν_o, and suppose they differ on a non-null set of pasts. Assume, for contradiction, that every bias statement over a rational interval and a value of n fails almost surely, in both directions. There are only countably many (q₁, q₂, n), so `ae_all_iff` combines these into one null set. Outside that set, step 2 makes μ_o and ν_o agree on every rational open interval. `measure_ext_Ioo_rat` then gives μ_o = ν_o almost surely, which is a contradiction.
4. (`main`) Apply step 3 to the kernels `hidden a b` and `hidden a' b`, or to the B-wing pair. Each is a Markov kernel, so it is finite. If the bias runs the other way, swap the two settings.
5. (`reverse`) If the kernels agreed almost surely, a bias x + 1/(n+1) ≤ x would hold on a non-null set. That is impossible for a finite x. So the Result implies the Hypothesis.

## Why the hypothesis is needed
In the world `W0`, built with `mkW`, the hidden state has the same law, a point mass at 0, for every setting. Any bias statement would then need x + 1/(n+1) ≤ x for a finite x, which is impossible. So the Result fails in this World. Nothing in the definition of a World forces the hidden law to respond to the settings. That response is exactly what retrocausality adds.

```lean
open MeasureTheory

/-- On a set of pasts of nonzero (outer) probability, the hidden state is more likely,
by at least `1/(n+1)`, to lie in the rational interval `(q₁, q₂)` under `Q` than under `P`. -/
def RobustBias (past : Measure ℝ) (P Q : ℝ → Measure ℝ) : Prop :=
  ∃ (q₁ q₂ : ℚ) (n : ℕ),
    ¬ ∀ᵐ o ∂past, ¬ (P o (Set.Ioo (q₁ : ℝ) (q₂ : ℝ)) + ((n : ENNReal) + 1)⁻¹
        ≤ Q o (Set.Ioo (q₁ : ℝ) (q₂ : ℝ)))

/-- Changing one future setting (other setting fixed) shifts the chance of a single
rational-interval event for the hidden state by a definite amount, on non-null pasts. -/
def Result (w : World) : Prop :=
  (∃ (a a' : Fin w.sA) (b : Fin w.sB), RobustBias w.past (w.hidden a b) (w.hidden a' b)) ∨
  (∃ (a : Fin w.sA) (b b' : Fin w.sB), RobustBias w.past (w.hidden a b) (w.hidden a b'))
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** Most of the English matches `RobustBias`. The direction (P o + 1/(n+1) ≤ Q o, so choosing the second setting raises the chance), the single rational interval, the fixed n and the one-wing setting pair are all stated correctly. "Nonzero probability" is really outer measure (¬∀ᵐ ¬). Because the kernels are measurable, the set is measurable anyway, so that wording is fine. But the claim also says "The converse also holds", and the summary calls the Result a full "countable, finite-resolution description". Lean only checked Hypothesis → Result. The converse (`reverse`) is extra, unverified by the stated check, and sold as part of the result. The headline "always shows up as" also suggests a physical finding where there is only a reformulation. The English claims more than was checked, so MATCH is NO.
- **FROM_WILD:** NO. The Result is the contrapositive of a standard measure-theory fact. Finite measures that agree on the countable π-system of rational open intervals are equal (π-λ / `measure_ext_Ioo_rat`). Add countable additivity of null sets (`ae_all_iff`) and the gap lemma for ENNReal. Nothing about retrocausality is used:
  - It doesn't use Minkowski causal order, spacelike separation, Born agreement (`agrees`), local causality, free settings or the quantum state.
  - The Hypothesis enters only as "two families of Markov kernels differ on a non-null set". That holds for any indexed family of kernels.
  - The labels "future setting" and "hidden state" are decorative. Rename `hidden` to any parameter-indexed kernel and the theorem is unchanged.
  - It is the same as saying that kernel inequality is witnessed on a countable generator. It says nothing about Price's proposal, Bell correlations or Lorentz invariance.
- **NOVELTY:** This is textbook uniqueness of measures on a generating π-system, applied pointwise under a countable union of null sets. Sources: [Wikipedia, Pi-system](https://en.wikipedia.org/wiki/Pi-system), [PlanetMath, uniqueness of measures extended from a π-system](https://planetmath.org/UniquenessOfMeasuresExtendedFromApisystem), [MA40042 notes](https://mpaldridge.github.io/assets/pdf/ma40042-notes-08.pdf) and [Alex Fu notes](https://alexyfu.github.io/2023-01-07.pdf). The kernel/a.e. version is a routine corollary (Kallenberg-style). I found no paper stating it in this exact form, but it is not a new result.
- **Search:** "kernels equal almost everywhere iff agree on countable generating pi-system rational intervals".
- **Verdict:** Not worth keeping. It is a general measure-theory lemma with physics labels on it, and the English overclaims by including an unchecked converse.
