# Retrocausal hidden states are not determined by the complete past

- Hypothesis: #3 Retrocausality ([file](../../hypotheses/003-retrocausality.md), [Lean](../../formal/H003.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [003-retrocausal-hidden-states-are-not-determined-by-the-complete-try2.lean](003-retrocausal-hidden-states-are-not-determined-by-the-complete-try2.lean)

## Result
In any world where the hypothesis holds, the hidden state cannot be a function of the complete past of the experiment. Take any rule `f` that assigns a value to each possible past `o`. Then for some pair of settings `(a, b)`, the hidden state differs from `f(o)` with positive probability, and this happens on a non-null set of pasts. This holds for every `f`, measurable or not.

In physical terms, retrocausality rules out Laplacian determinism of the hidden variable by its past. Even a demon who knew the entire past light-cone history, including every factor that influences the setting choices, could not predict the hidden state with certainty. Part of what fixes the hidden state has to come from the future.

## How it follows from the hypothesis
1. Suppose the result fails for some `f`. Then for every pair of settings `(a, b)` and almost every past `o`, the hidden state law gives zero probability to everything except `f(o)`.
2. A probability measure on ℝ that gives zero probability to everything except a single point `x` is the point mass at `x`. This is proved directly (lemma `eq_dirac_of_compl`). Take any measurable set `s`. If `x` is in `s`, the complement of `s` is null, so `s` has probability 1. Otherwise `s` lies inside the null set and has probability 0.
3. Each `w.hidden a b` is a Markov kernel, so every `hidden a b o` is a probability measure. Steps 1 and 2 then give `hidden a b o = δ_{f(o)}` for every pair of settings `(a, b)`, for almost every past `o`.
4. The right-hand side does not involve the settings. Take two of these almost-sure statements, for `(a, b)` and `(a', b)` or for `(a, b)` and `(a, b')`. Together they give `hidden a b o = hidden a' b o` (or `= hidden a b' o`) for almost every past. This contradicts both branches of the hypothesis.

## Why the hypothesis is needed
Use the world `mkW` where every setting gives the same kernel, the constant point mass at 0. This is the world already used in `notAlways`. The hidden state is surely 0 whatever the past and the settings. So the rule `f ≡ 0` determines it exactly, and the result fails. This world satisfies everything in `World`, including the Born rule agreement in `agrees`. So nothing in the kinematics, the causal structure, or quantum agreement rules out a past-determined hidden state. The retrocausal dependence is what forces it out.

The converse does not hold. A hidden state can be random given the past without depending on any future setting. So the result is strictly weaker than the hypothesis and does not restate it.

```lean
/-- The hidden state is not almost surely a function of the complete past:
whatever rule `f` maps pasts to hidden values, for some settings the hidden state
differs from `f o` with positive probability, on a non-null set of pasts. -/
def Result (w : World) : Prop :=
  ∀ f : ℝ → ℝ, ∃ (a : Fin w.sA) (b : Fin w.sB),
    ¬ ∀ᵐ o ∂w.past, w.hidden a b o {f o}ᶜ = 0
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH fails because the English claims more than `Result` says.** `Result` is about the counterfactual kernels `hidden a b`, including setting pairs that are never chosen. The `(a, b)` it produces can have `choose o (a, b) = 0` for almost every past. In that case the *actual* hidden state can still be exactly a function of the past. So the claim "even a demon who knew the entire past light-cone… could not predict the hidden state with certainty" does not follow. Neither does "part of what fixes the hidden state has to come from the future". That second sentence is the hypothesis restated, not something derived. The formal result also only rules out a function of the past *alone*. In the `sat` witness the hidden state is a point mass fixed by the settings, so it is fully determined by the past plus the settings. The words "Laplacian determinism ruled out" hide this.
- **FROM_WILD fails because the hypothesis is used only in a trivial way.** The hypothesis says the kernel `hidden a b o` is not almost surely constant in one setting. The result says these kernels are not all almost surely equal to one setting-independent point mass δ_{f(o)}. If something is the same point mass for every setting, then it is the same across settings. So the proof is "not constant ⇒ not a particular constant", plus a routine lemma that a probability measure whose complement-of-a-point is null is a Dirac mass. Nothing physical is involved. Spacetime structure, Born-rule agreement (`agrees`), `LocallyCausal` and `FreeSettings` play no part. The result is a weakening of the hypothesis's own definition, so it is close to a restatement. Showing the converse fails does not help: being a strictly weaker logical consequence is exactly the "trivial consequence" case.
- **NOVELTY: KNOWN.** Retrocausal models are *defined* by the hidden variable depending on future settings, i.e. a violation of measurement independence. That such a hidden state is not fixed by the past alone (unlike superdeterminism, where past initial conditions carry the correlation) is standard framing. Search: "retrocausal hidden variable depends on future measurement settings, not determined by past, measurement independence violation". Relevant hits: [Price & Wharton, Dispelling the Quantum Spooks (1307.7744)](https://arxiv.org/pdf/1307.7744); [2003.11989](https://arxiv.org/pdf/2003.11989v3); [Quantum Eraser Paradox (2111.09347)](https://arxiv.org/pdf/2111.09347); [Brans model time-dilation (1908.00212)](https://arxiv.org/pdf/1908.00212); [Invariant-set theory analysis (2107.04761)](https://arxiv.org/pdf/2107.04761); [2501.11064](https://pdf.arxiv.org/pdf/2501.11064); [1510.06712](https://arxiv.org/pdf/1510.06712.pdf). The source paper is [Price, arXiv:1002.0906](https://arxiv.org/abs/1002.0906).
- **Verdict: discard.** The result is a definitional tautology dressed up in physics language, and the English overstates it.
