# Under Sarnak's conjecture, no zero-entropy system can predict the Möbius function with mean-square error below 1/3

- Hypothesis: #98 Sarnak Mobius disjointness conjecture ([file](../../hypotheses/098-sarnak-mobius-disjointness-conjecture.md), [Lean](../../formal/H098.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [098-under-sarnak-s-conjecture-no-zero-entropy-system-can-predict-try2.lean](098-under-sarnak-s-conjecture-no-zero-entropy-system-can-predict-try2.lean)

## Result
Take any compact metric space X, any continuous map T : X → X with zero topological entropy, any continuous f : X → ℝ and any starting point x. Then for every ε > 0, once N is large enough,

(1/N) ∑_{n<N} (μ(n) − f(Tⁿx))² ≥ 1/3 − ε.

Put another way, a deterministic low-complexity process cannot track the Möbius function. Every zero-entropy prediction rule has a mean-square error that eventually stays at or above 1/3. (The argument gives the squarefree density 6/π² ≈ 0.61 as the sharp constant. The Lean proof uses the elementary bound 1/3.)

## How it follows from the hypothesis
1. **A square sum identity.** For each n, (μ(n) − a(n))² = μ(n)² − 2μ(n)a(n) + a(n)² ≥ μ(n)² − 2μ(n)a(n). Summing gives ∑(μ − a)² ≥ ∑μ² − 2∑μa.
2. **A lower bound on squarefree numbers.** μ(n)² = 1 when n is squarefree and 0 otherwise. If 0 < n < N is not squarefree, then k² ∣ n for some 2 ≤ k ≤ n. So the count of such n is at most ∑_{k≥2} ⌊N/k²⌋ ≤ N·∑_{k≥2} 1/k². The tail sum is at most 2/3, by the telescoping bound 1/(k+2)² ≤ 2/(2k+3) − 2/(2k+5), proved by induction. Adding 1 for n = 0 shows that at most 1 + 2N/3 integers below N are non-squarefree. Hence ∑_{n<N} μ(n)² ≥ N/3 − 1.
3. **Applying the hypothesis.** Apply it to the same system (X, T, f, x). This gives (1/N)∑ μ(n) f(Tⁿx) → 0, so eventually it is below ε/4. Also 1/N < ε/2 eventually.
4. **Combining.** Multiply the inequality from step 1 by 1/N and use step 2: (1/N)∑(μ − a)² ≥ 1/3 − 1/N − 2·(1/N)∑μa > 1/3 − ε/2 − ε/2 = 1/3 − ε.

## Why the hypothesis is needed
Without the hypothesis, nothing stops a zero-entropy system from producing a sequence that correlates positively with μ, which would push the error below the squarefree density. Excluding this for every compact zero-entropy system is the open, deterministic-versus-random content of Sarnak's conjecture. Known cases only cover specific families (rotations, nilsystems, some substitutions and others). They give no bound for an arbitrary zero-entropy predictor. Step 3 is the only place the correlation term is controlled. The rest of the argument only supplies the arithmetic fact that μ² has positive lower density. That fact turns orthogonality into a quantitative statement that μ cannot be predicted.

```lean
open Filter Topology Finset

/-- No zero-entropy topological dynamical system on a compact metric space predicts the
Möbius function with asymptotic mean-square error below `1/3`. -/
def Result : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] (T : X → X),
    Continuous T →
    Dynamics.coverEntropy T Set.univ = 0 →
    ∀ (f : X → ℝ), Continuous f → ∀ x : X, ∀ ε : ℝ, ε > 0 →
      ∀ᶠ N : ℕ in atTop,
        1 / 3 - ε ≤ (1 / (N : ℝ)) *
          ∑ n ∈ range N, (((ArithmeticFunction.moebius n : ℤ) : ℝ) - f (T^[n] x)) ^ 2
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **Match.** The formal statement in the English "Result" section is exactly the Lean `Result`: for every ε > 0, eventually (1/N)∑(μ(n) − f(Tⁿx))² ≥ 1/3 − ε. That means the lim inf is at least 1/3. One informal sentence overstates this, saying the error "eventually stays at or above 1/3". Lean only gives 1/3 − ε. The rest is a side remark: the sharp constant 6/π² is correct under the hypothesis, since f = 0 attains it, but it is not what was formalised. Because the main statement matches exactly, I answer YES, with that caveat.
- **From the wild part: NO.** The hypothesis is used, but only trivially. The Result is the hypothesis plus one algebraic line: (μ − a)² ≥ μ² − 2μa, so mean-square error ≥ (density of μ²) − 2·(mean correlation). Sarnak's conjecture makes the correlation term vanish, and a crude bound on the density of squarefree numbers does the rest. So this is Sarnak orthogonality with the definition of a square expanded, not a new consequence. It is also weaker than what the same argument gives: error ≥ 6/π² + lim inf of the mean of f(Tⁿx)². The result does need the hypothesis: proving it without Sarnak for every zero-entropy system looks open. So this is not a known theorem in disguise. It fails the criterion "hypothesis used only in a trivial … way / restatement". It is not worth keeping as a hypothesis-driven result.
- **Novelty.** I searched for "Möbius function cannot be approximated by zero entropy sequence Besicovitch distance unconditional" and found no explicit statement of the 1/3 (or 6/π²) bound. Related literature:
  - Hanson–Lemańczyk–Shi–Yan: Toeplitz approximation in the Besicovitch distance.
  - Algom–Wang: arbitrarily slow decay in Möbius disjointness (arXiv 2202.09491).
  - A 2026 spectral paper on the Möbius–Sarnak process (arXiv 2607.29275).
  
  "Sarnak ⇒ μ is not predictable by deterministic sequences" is folklore-level motivation for the conjecture, so the result is not found as stated but is unlikely to be new in substance.

Sources:
- [Arbitrarily slow decay in the Möbius disjointness conjecture (Algom–Wang)](https://arxiv.org/pdf/2202.09491)
- [Cambridge ETDS version](https://cambridge.org/core/services/aop-cambridge-core/content/view/50468D11432E7EC559DD34F716ACB708/S014338572200061Xa.pdf/arbitrarily-slow-decay-in-the-mobius-disjointness-conjecture.pdf)
- [Arbitrarily slow decay in log-averaged Sarnak](https://arxiv.org/html/2406.06956v1)
- [Spectral analysis of the Möbius–Sarnak process](https://arxiv.org/pdf/2607.29275)
- [Counter-example for polynomial Sarnak](https://arxiv.org/pdf/2002.12421v1)
