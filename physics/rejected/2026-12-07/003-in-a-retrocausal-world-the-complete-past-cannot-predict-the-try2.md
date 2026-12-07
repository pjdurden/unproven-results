# In a retrocausal world, the complete past cannot predict the hidden state with certainty

- Hypothesis: #3 Retrocausality ([file](../../hypotheses/003-retrocausality.md), [Lean](../../formal/H003.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [003-in-a-retrocausal-world-the-complete-past-cannot-predict-the-try2.lean](003-in-a-retrocausal-world-the-complete-past-cannot-predict-the-try2.lean)

## Result
Suppose a hidden-state model of a two-wing experiment is retrocausal in Price's sense. Then nothing computed from the complete past can predict the hidden state with certainty. More precisely: take any rule `f` that assigns a predicted hidden value `f(o)` to each past `o`, with no measurability requirement. Then there is some setting pair `(a, b)` for which, on a non-null set of pasts, the hidden state misses `f(o)` with positive probability.

This holds even though the hidden state sits at an event in the causal past of both measurements. Its location is fully "in the past", yet its value is not fixed by the full past record.

## How it follows from the hypothesis
1. **Lemma (`eq_dirac_of_compl_null`).** A probability measure on ℝ that gives zero weight to the complement of `{x}` is the point mass at `x`. For measurable `s`: if `x ∈ s`, then `sᶜ ⊆ {x}ᶜ`, so `μ sᶜ = 0`, and `μ s + μ sᶜ = 1` gives `μ s = 1`. If `x ∉ s`, then `s ⊆ {x}ᶜ`, so `μ s = 0`.
2. Assume Result fails for some predictor `f`. Then for every setting pair `(a, b)`, for almost every past `o`, the law `hidden a b o` gives zero weight to `{f o}ᶜ`.
3. Each `hidden a b o` is a probability measure, because the kernel is Markov. By step 1, for every `(a, b)` and almost every past, `hidden a b o` is the point mass at `f(o)`. That point mass does not depend on the settings.
4. Intersect the two almost-sure sets for `(a, b)` and `(a', b)`, or for `(a, b)` and `(a, b')`. On that set both laws equal the point mass at `f(o)`, so they agree almost everywhere. This contradicts whichever half of the retrocausality hypothesis holds.

## Why the hypothesis is needed
Take the world from `mkW` where every setting gives the hidden state the constant law "point mass at 0". The constant predictor `f(o) = 0` is then right with probability one for every setting pair and every past, so Result fails. The source of Result is retrocausality itself. If the hidden state could be read off the past with certainty, its law would be the same point mass whatever the future settings are. That would rule out any dependence on future settings.

```lean
open MeasureTheory ProbabilityTheory

/-- Every past-based predictor `f` of the hidden state fails with positive probability,
on a non-null set of pasts, for some choice of settings. -/
def Result (w : World) : Prop :=
  ∀ f : ℝ → ℝ, ∃ (a : Fin w.sA) (b : Fin w.sB),
    ¬ ∀ᵐ o ∂w.past, w.hidden a b o ({f o}ᶜ) = 0
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH fails because the headline claims more than Result says.** The headline says "the complete past cannot predict the hidden state with certainty." Result says less. For some setting pair (a, b), the kernel `hidden a b`, read as a counterfactual "were the settings set to a, b", is not almost surely the point mass at f(o). That pair can be one that is never chosen. `choose` may depend on the past and may put zero weight on (a, b). If `choose o = pure(g o)`, the settings are fixed by the past. Then the hidden state that actually occurs can still be a point mass at some function of o, so the past predicts it with certainty. Result only rules out one predictor that works for every setting pair, observed or not. The detailed "More precisely" paragraph matches the formal statement, but the title and the "nothing computed from the complete past" sentence do not.
- **FROM_WILD fails because the proof only uses a definition.** The step is: if every `hidden a b o` almost surely equals the same point mass at f(o), then they are all equal almost surely, so `hidden` does not depend on the settings. That is the contrapositive of the definition of Hypothesis, plus the lemma that a probability measure giving zero weight to {x}ᶜ is the point mass at x. No physics is involved. Spacetime structure, Born-rule agreement, positivity and spacelike separation play no part. Retrocausality enters only as "the kernel is not constant in the settings." Result also holds whenever the hidden state is not a point mass, with no setting dependence at all. That is ordinary indeterminism, so Result is not specific to retrocausality. The `mkW` counterexample only shows that a constant point-mass model fails Result, which is the same tautology.
- **Novelty: this is a restatement of the starting assumption of the retrocausal programme.** Price, Wharton and Evans already state that the hidden state is "not determined solely by the past … determined also by the future measurement." Result is that sentence in measure-theoretic form, plus a trivial lemma. Search: "retrocausal hidden variable model hidden state not determined by past, depends on future measurement settings Price Wharton." Sources: [Price 2010, arXiv:1002.0906](https://www.arxiv.org/pdf/1002.0906v3), [Price & Wharton, arXiv:1307.7744](https://arxiv.org/pdf/1307.7744), [Wharton, arXiv:1510.06712](https://arxiv.org/pdf/1510.06712.pdf), [Corry, PhilArchive](https://philarchive.org/archive/CORRMF-2), [arXiv:1506.08925](https://arxiv.org/pdf/1506.08925).
- **Verdict:** Not worth keeping. It is a tautology dressed up as a theorem, and the headline overclaims what it shows about prediction in the actual world.
