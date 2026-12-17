# Under Sarnak's conjecture, no zero-entropy predictor gets the sign of μ right on more than about half of the squarefree integers

- Hypothesis: #98 Sarnak Mobius disjointness conjecture ([file](../../hypotheses/098-sarnak-mobius-disjointness-conjecture.md), [Lean](../../formal/H098.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [098-under-sarnak-s-conjecture-no-zero-entropy-predictor-gets-the-try2.lean](098-under-sarnak-s-conjecture-no-zero-entropy-predictor-gets-the-try2.lean)

## Result
Take any compact metric dynamical system (X, T) with T continuous and zero topological entropy, any starting point x, and any continuous "guess" function f : X → {−1, 0, 1}. At time n the system guesses μ(n) as f(Tⁿx); the value 0 means it declines to guess. Then for every ε > 0 and all large N:

#{ n < N : μ(n) ≠ 0 and the guess f(Tⁿx) equals μ(n) } ≤ ½ · #{ n < N : n squarefree } + εN.

So a deterministic process of zero complexity cannot predict the sign of the Möbius function on the squarefree integers better than a fair coin, even if it may decline to guess at chosen times. This is the "why wild" heuristic stated as an inequality about correct guesses. Unconditionally the statement is open. For example, it includes all symbolic zero-entropy predictors (subshifts of subexponential word complexity), and Möbius disjointness is not known for that class.

## How it follows from the hypothesis
1. Set m(n) = μ(n) ∈ {−1, 0, 1} and a(n) = f(Tⁿx) ∈ {−1, 0, 1}. The hypothesis, applied to the given system and observable, gives (1/N) Σ_{n<N} m(n)a(n) → 0. So for all large N, Σ_{n<N} m(n)a(n) < 2εN.
2. Pointwise inequality (lemma `pt`): for k ∈ {−1, 0, 1} and a ∈ {−1, 0, 1},
   [k ≠ 0 and k = a] ≤ ½[k ≠ 0] + ½·k·a.
   If the guess is correct and nonzero, both sides are 1. If k ≠ 0 and the guess is wrong or 0, the right side is at least ½ − ½ = 0. If k = 0, both sides are 0. Lean checks all nine cases.
3. Write both counts as sums of indicators and sum the pointwise inequality over n < N. This gives
   #correct ≤ ½ #squarefree + ½ Σ m(n)a(n).
4. Put in the bound from step 1: #correct ≤ ½ #squarefree + εN.

## Why the hypothesis is needed
The guess sequence f(Tⁿx) can come from any zero-entropy system: for example, any subshift of subexponential complexity, or any uniquely ergodic zero-entropy system without a known structure theory. For most such systems, μ is not known to be uncorrelated with the guess sequence. The bound in the Result fails exactly when such a sequence has a positive correlation with μ. Ruling that out across the whole zero-entropy class is the open part of Sarnak's conjecture. Known cases (periodic systems, rotations, nilsystems, horocycle flows and other special families) cover only some predictors, not arbitrary zero-entropy ones. The argument uses the hypothesis with the system given in the statement. It does not reduce to a finite or periodic system.

```lean
open Filter Topology Finset

/-- No zero-entropy `{-1,0,1}`-valued predictor guesses the Möbius sign correctly on more
than half of the squarefree integers below `N`, up to `εN`. -/
def Result : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] (T : X → X),
    Continuous T →
    Dynamics.coverEntropy T Set.univ = 0 →
    ∀ (f : X → ℝ), Continuous f → (∀ y, f y = -1 ∨ f y = 0 ∨ f y = 1) →
    ∀ x : X, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop,
        (((range N).filter (fun n => ArithmeticFunction.moebius n ≠ 0 ∧
            ((ArithmeticFunction.moebius n : ℤ) : ℝ) = f (T^[n] x))).card : ℝ)
          ≤ (((range N).filter (fun n => ArithmeticFunction.moebius n ≠ 0)).card : ℝ) / 2
            + ε * N
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English text says what the Lean Result says. The Result covers continuous T with zero `coverEntropy`, a continuous f taking values in {−1, 0, 1}, and the bound #{μ(n) ≠ 0 and μ(n) = f(Tⁿx)} ≤ ½·#squarefree + εN eventually. The English adds nothing beyond that. One mild overstatement: "no better than a fair coin" is a gloss. The bound is one-sided, and it is measured against half of all squarefree n, not half of the n where the predictor makes a guess.
- **From the wild part: no.** This is a special case of the hypothesis followed by a nine-case pointwise inequality.
  - Restriction: it applies the hypothesis to one class of observables, continuous f into {−1, 0, 1}.
  - Weakening: it keeps one side of the limit Σμ(n)a(n) = o(N). Since #correct − ½#sqfree ≤ ½Σμa, the Result is just o(N) correlation rewritten as a count.
  - Nothing new is gained. No new system is built, there is no reduction, and nothing beyond the instantiated hypothesis is used. This is the "restatement or special case" exclusion.
  - Restricting f this way also adds nothing. A continuous f into {−1, 0, 1} on a compact metric space is locally constant, so it is a clopen 3-coding. That makes it exactly the symbolic, zero-entropy-subshift form of Sarnak's conjecture. The literature already knows that form is equivalent to the full conjecture, since every zero-entropy system extends to a zero-entropy subshift.
  - So the Result is the conjecture's own symbolic special case, written as "prediction". It is not a consequence that depends on the wild part in a non-trivial way. On connected X, f is constant and the Result reduces to Σμ = o(N), i.e. the Prime Number Theorem.
- **Novelty: known.** "μ cannot be predicted by a deterministic, zero-entropy sequence" is the standard heuristic reading of Möbius disjointness. It appears in Sarnak's lectures and in surveys such as the source arXiv:1710.04039 (Ferenczi–Kułaga-Przymus–Lemańczyk). The reduction to subshifts and finite-alphabet sequences is well established. My search found no paper stating this exact counting inequality, but it is a one-line corollary of the definition, so it doesn't count as a new result.
- **Search:** "Sarnak conjecture Möbius disjointness zero entropy subshift prediction sign of Möbius function equivalent symbolic systems" (standard mode).
- **Sources:**
  - [arXiv 1710.04039](https://arxiv.org/pdf/1710.04039)
  - [arXiv 2202.09491](https://pdf.arxiv.org/pdf/2202.09491)
  - [Reducing the Sarnak Conjecture to Toeplitz systems, arXiv 1908.07554](https://arxiv.org/pdf/1908.07554)
  - [Substitutions and Möbius disjointness, arXiv 1507.01123](https://arxiv.org/pdf/1507.01123)
  - [Sarnak's conjecture for a class of rank-one subshifts (AMS)](https://www.ams.org/bproc/2022-09-42/S2330-1511-2022-00148-2/viewer)
  - [arXiv 2109.01200](https://arxiv.org/pdf/2109.01200)
  - [Dendrite maps, arXiv 2012.14354](https://arxiv.org/pdf/2012.14354)
  - [Cambridge core reader](https://www.cambridge.org/core/product/50468D11432E7EC559DD34F716ACB708/core-reader)
- **Verdict:** not worth keeping. It is a trivial restatement of a special case of the hypothesis.
