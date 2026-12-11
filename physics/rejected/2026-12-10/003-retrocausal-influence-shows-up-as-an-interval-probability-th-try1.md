# Retrocausal influence shows up as an interval probability that depends on which of two distinct future settings is chosen

- Hypothesis: #3 Retrocausality ([file](../../hypotheses/003-retrocausality.md), [Lean](../../formal/H003.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [003-retrocausal-influence-shows-up-as-an-interval-probability-th-try1.lean](003-retrocausal-influence-shows-up-as-an-interval-probability-th-try1.lean)

## Result

Take any hidden-state account of a two-wing Bell-type experiment that is retrocausal in the sense of the hypothesis. Then the dependence on the future shows up in one concrete, finitely specified observable. One wing has two different settings, and there is an open interval of hidden-state values with rational endpoints, with this property: for a set of complete pasts with positive probability, switching between the two settings changes the chance that the hidden state falls in that interval. The other wing's setting and the whole past stay fixed while this happens.

So the hypothesis is not a claim that two measures differ in some way nobody can pin down. It always reduces to a countably indexed, operational quantity: the probability of one rational window, compared under two genuinely different future choices. The converse also holds, so this witness is a complete test for retrocausality.

## How it follows from the hypothesis

1. The hypothesis supplies settings a, a' on wing A with b fixed (the other case is symmetric) such that the laws `hidden a b o` and `hidden a' b o` do not agree for almost every past o.
2. The two settings must be distinct. If a = a', the two laws would be identical for every past, which contradicts step 1.
3. Argue by contradiction. Suppose that for every pair of rationals q, r, the set of pasts where the two laws give different mass to (q, r) is null. By `ae_iff`, for each such pair the two laws agree on (q, r) for almost every past.
4. ℚ × ℚ is countable, so `ae_all_iff` (applied twice) combines these almost-sure statements into one: for almost every past, the two laws agree on every rational open interval.
5. Each `hidden a b o` is a probability measure because the kernel is Markov, so it is finite and therefore locally finite. By `Real.measure_ext_Ioo_rat`, two such measures on ℝ that agree on all rational open intervals are equal. So the laws agree for almost every past, which contradicts step 1.
6. Converse: if the laws agreed almost surely, they would almost surely give the same mass to every interval. So any witness of the Result yields the hypothesis.

## Why the hypothesis is needed

If the hidden state's law ignores the settings, no setting pair and no interval has a probability that moves. In the world from `notAlways`, every setting gives the same constant kernel, so the Result fails there; this follows from the converse together with `notAlways`. Without retrocausal dependence there is nothing for the interval probability to detect.

```lean
open MeasureTheory ProbabilityTheory

/-- Retrocausal influence is visible in a concrete observable: for two distinct
settings of one wing (other setting fixed), the probability that the hidden state
lies in some rational open interval differs on a non-null set of pasts. -/
def Result (w : World) : Prop :=
  (∃ (a a' : Fin w.sA) (b : Fin w.sB), a ≠ a' ∧ ∃ q r : ℚ,
      w.past {o | w.hidden a b o (Set.Ioo (q : ℝ) r) ≠ w.hidden a' b o (Set.Ioo (q : ℝ) r)}
        ≠ 0) ∨
  (∃ (a : Fin w.sA) (b b' : Fin w.sB), b ≠ b' ∧ ∃ q r : ℚ,
      w.past {o | w.hidden a b o (Set.Ioo (q : ℝ) r) ≠ w.hidden a b' o (Set.Ioo (q : ℝ) r)}
        ≠ 0)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH: NO.** The English says more than `Result` does, in three ways:
- It says "the converse also holds, so this witness is a complete test for retrocausality." `Result` states one direction only. The converse may be easy, but it is not part of the formal statement.
- It calls the witness "a concrete observable" and "an operational quantity." But `hidden a b o (Ioo q r)` is the probability that the *hidden* state lands in an interval, given the complete past. By construction it is not observable. The `agrees` field forces the observed statistics to match quantum mechanics, so no experiment could ever measure this interval probability. Calling it "operational" misdescribes the result. That matters here, because untestability is the whole status of this hypothesis.
- "Positive probability" for `≠ 0` and the `a ≠ a'` clause are fine.

**FROM_WILD: NO.** `Result` is just `Hypothesis` restated through a standard fact from measure theory: finite measures on ℝ are determined by their values on rational open intervals (a countable π-system that generates the Borel sets). Combine that with `ae_all_iff` over the countable set ℚ×ℚ and you are done. The proof uses nothing about the physics:
- not Minkowski causal order (`Precedes`, `Spacelike`)
- not `agrees` or the Born rule
- not locality or free settings
- not even the fact that the dependence is on *future* settings

Swap the kernel family for any setting-indexed family of Markov kernels on ℝ and the same argument goes through. The step showing `a ≠ a'` is trivial. The proof never touches the wild content, that effects precede causes. It just renames "these kernels differ almost surely" as "they differ on some rational interval on a non-null set," so the two statements are essentially the same. The "why the hypothesis is needed" section adds nothing: of course the Result fails when the kernels ignore the settings.

**NOVELTY: KNOWN.** The mathematical core is textbook: a measure is determined by its values on a generating π-system (Dynkin's π-λ theorem, Carathéodory uniqueness), and Mathlib already has it as `Real.measure_ext_Ioo_rat`. The physics framing is also standard. A retrocausal model is exactly one where the hidden-variable distribution depends on the measurement settings, i.e. one that violates the statistical-independence ("no retrocausality") assumption of Bell's theorem. Price spells this out in the source paper, and later work by Wharton et al. formalizes it. I searched for Price's paper and the follow-up literature on how hidden-state distributions depend on settings, and found no new content here.

Verdict: not worth keeping. It is a tautological restatement of the hypothesis using measure-theoretic uniqueness, and the English oversells it as an "operational" test.

Sources:
- [Price, arXiv:1002.0906 (v3)](https://www.arxiv.org/abs/1002.0906v3)
- [ar5iv HTML of 1002.0906](https://ar5iv.labs.arxiv.org/html/1002.0906)
- [PhilSci archive 8879](https://philsci-archive.pitt.edu/8879)
- [PhilSci archive 5133](https://philsci-archive.pitt.edu/5133)
- [Wharton et al., arXiv:1607.07871](https://ar5iv.arxiv.org/html/1607.07871)
- [Price & Wharton, arXiv:1307.7744](https://arxiv.org/pdf/1307.7744)
