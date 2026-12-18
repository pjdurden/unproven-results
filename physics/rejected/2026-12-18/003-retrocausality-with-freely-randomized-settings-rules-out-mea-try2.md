# Retrocausality with freely randomized settings rules out measurement independence

- Hypothesis: #3 Retrocausality ([file](../../hypotheses/003-retrocausality.md), [Lean](../../formal/H003.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [003-retrocausality-with-freely-randomized-settings-rules-out-mea-try2.lean](003-retrocausality-with-freely-randomized-settings-rules-out-mea-try2.lean)

## Result

Suppose a world's settings are chosen freely: the choice ignores the complete past, and every setting pair has positive probability. Then no law of the hidden state given the past that is independent of the settings can reproduce the realized statistics. That is, there is no kernel κ such that, for every setting pair (a, b), every set T of pasts and every set S of hidden states, the joint chance of "past in T, settings (a, b) chosen, hidden state in S" equals ∫_T choose(a, b) · κ(S).

So retrocausality with free choice forces a statistical dependence between the hidden state and the settings, even after conditioning on the complete past. Measurement independence fails, and the failure does not come from a common cause in the past.

## How it follows from the hypothesis

1. Assume the settings are free with full support: choose(o) = q almost surely, with q(a, b) ≠ 0 for every (a, b). Also assume, for contradiction, that a kernel κ reproduces every joint frequency.
2. Fix (a, b) and a Borel set S. Consider the two functions o ↦ choose(o)(a, b) · hidden_ab(o)(S) and o ↦ choose(o)(a, b) · κ(o)(S). Both are measurable, and they have the same integral over every measurable set of pasts. The past measure is a probability measure, so the two functions agree almost everywhere.
3. On the full-measure set where choose(o) = q, cancel the factor q(a, b). It is nonzero by full support and finite because it is a PMF value. This gives hidden_ab(o)(S) = κ(o)(S) almost surely, for each S.
4. Apply step 3 to the countably many open intervals with rational endpoints and intersect the null sets. Since hidden_ab(o) is a probability measure, those intervals determine it. So hidden_ab(o) = κ(o) for almost every past, and this holds for every setting pair.
5. Therefore, for any a, a', b (or any a, b, b'), the hidden laws agree almost surely. This contradicts the Hypothesis.

## Why the hypothesis is needed

Take a world with one setting on each wing. Its settings are trivially free with full support, and κ = hidden(0, 0) reproduces every joint frequency, so Result fails there. Without retrocausality, free settings are compatible with measurement independence. The hidden state's dependence on the settings comes only from the hypothesis.

```lean
open MeasureTheory ProbabilityTheory

/-- The settings ignore the complete past, and every setting pair has positive chance. -/
def FullyRandomSettings (w : World) : Prop :=
  ∃ q : PMF (Fin w.sA × Fin w.sB), (∀ s, q s ≠ 0) ∧ ∀ᵐ o ∂w.past, w.choose o = q

/-- Measurement independence given the past: one setting-independent conditional law
`κ` of the hidden state reproduces every realized joint frequency of
(past in T, settings (a,b), hidden state in S). -/
def MeasurementIndependent (w : World) : Prop :=
  ∃ κ : Kernel ℝ ℝ, ∀ (a : Fin w.sA) (b : Fin w.sB) (T S : Set ℝ),
    MeasurableSet T → MeasurableSet S →
      ∫⁻ o in T, w.choose o (a, b) * w.hidden a b o S ∂w.past
        = ∫⁻ o in T, w.choose o (a, b) * κ o S ∂w.past

def Result (w : World) : Prop :=
  FullyRandomSettings w → ¬ MeasurementIndependent w
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim follows the Lean `Result` closely. `Result` says that full-support free settings imply that no setting-independent kernel κ reproduces every joint frequency of (past in T, settings (a,b), hidden in S). The English says the same thing. The headline line "the failure does not come from a common cause in the past" is interpretation, not part of the formal claim. Still, it matches what conditioning on the full past means here, so it doesn't overreach in any important way.
- **FROM_WILD: NO.** The hypothesis is used, but only by restating it.
  - `Hypothesis` says the counterfactual hidden-state kernel `hidden a b` changes with a future setting on a non-null set of pasts.
  - `MeasurementIndependent` says one setting-independent κ matches `choose·hidden_ab` on every measurable T × S.
  - With full-support settings that ignore the past, `choose = q` with q(a,b) ≠ 0 almost surely, so the q factor cancels. Then MI becomes "hidden_ab = κ almost everywhere for all (a,b)", which is exactly ¬Hypothesis. The rest is routine measure theory: equal integrals over all sets give a.e. equality, and countably many rational intervals determine a measure.
  - So `Result` is essentially the contrapositive of the definition, with full support connecting the counterfactual kernel to the observed statistics. Nothing physical is derived: the Born-rule agreement, spacelike separation, local causality and the Bell setup play no part. The "wild" content (future settings affect the past hidden state) is by definition a failure of measurement independence. This is a restatement, not a consequence.
- **NOVELTY: KNOWN.** The retrocausality literature states it as the defining move: retrocausal models give up Bell's Statistical/Measurement Independence so that settings can influence hidden variables in their past. See Price & Wharton, and the Wharton & Argaman review (Rev. Mod. Phys. 2020). Searched "retrocausality violates measurement independence statistical independence hidden variables Bell Wharton Argaman". Relevant hits:
  - [arXiv 2102.02392](https://arxiv.org/pdf/2102.02392.pdf)
  - [PMC7512812 (Argaman, Entropy 2018)](https://pmc.ncbi.nlm.nih.gov/articles/PMC7512812)
  - [arXiv 2201.12934 Two Roads to Retrocausality](https://arxiv.org/pdf/2201.12934)
  - [arXiv 2309.10969 Bell Correlations as Selection Artefacts](https://arxiv.org/html/2309.10969v3)
  - [arXiv 2007.11903 Measurement-dependence cost: causal vs retrocausal](https://arxiv.org/pdf/2007.11903)
- **Verdict:** not worth keeping. It is a correct formalisation of a definitional tautology that the field already knows.
