# No zero-entropy ±1 predictor beats a coin flip at guessing the Möbius function

- Hypothesis: #98 Sarnak Mobius disjointness conjecture ([file](../../hypotheses/098-sarnak-mobius-disjointness-conjecture.md), [Lean](../../formal/H098.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [098-no-zero-entropy-1-predictor-beats-a-coin-flip-at-guessing-th-try2.lean](098-no-zero-entropy-1-predictor-beats-a-coin-flip-at-guessing-th-try2.lean)

## Result
Take any compact metric dynamical system (X, T) where T is continuous and has zero topological entropy. Take any continuous observable f : X → {−1, +1} and any starting point x. Use the deterministic sequence b(n) = f(Tⁿx) to guess μ(n). Let A(N) be the number of n < N where the guess is exactly right (μ(n) = b(n)). Let Q(N) be the number of squarefree n < N (μ(n) ≠ 0). Then

  (A(N) − Q(N)/2) / N → 0.

The guess can only be right when n is squarefree. Among those n, any such low-complexity sign predictor gets the sign of μ(n) right exactly half the time, up to o(N). In other words, no deterministic zero-entropy process can predict the parity of the number of prime factors any better than a fair coin.

## How it follows from the hypothesis
1. Every μ(n) is −1, 0 or 1. If n is not squarefree, μ(n) = 0. If n is squarefree, μ(n) = (−1)^Ω(n), and that power is ±1.
2. Pointwise identity. When b(n) is ±1:
   1[μ(n) = b(n)] − ½·1[μ(n) ≠ 0] = ½·μ(n)b(n).
   This is checked over the six combinations of μ(n) ∈ {−1, 0, 1} and b(n) ∈ {±1}.
3. Write the two counts as sums of indicators and sum the identity over n < N. This gives A(N) − Q(N)/2 = ½ Σ_{n<N} μ(n) b(n).
4. Sarnak's hypothesis, applied to (X, T, f, x), gives (1/N) Σ_{n<N} μ(n) f(Tⁿx) → 0. Multiplying by ½ and using step 3 gives (A(N) − Q(N)/2)/N → 0.

## Why the hypothesis is needed
The Result covers every zero-entropy system with a clopen ±1 partition. That includes every zero-entropy subshift on two symbols, so every binary sequence whose subword complexity grows subexponentially gives a valid predictor. For such a general class, the cancellation in step 4 is exactly the open content of Sarnak's conjecture. It is known only for special families: periodic sequences, rotations, nilsystems, horocycle flows, some automatic sequences, and so on. No unconditional method controls Σ μ(n)b(n) for an arbitrary zero-entropy b. The hypothesis provides that cancellation, and the counting identity turns it into the statement about guessing.

```lean
open Filter Topology Finset

/-- Number of `n < N` at which the guess `b n` equals `μ n`. -/
def agreeCount (b : ℕ → ℝ) (N : ℕ) : ℕ :=
  ((range N).filter (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℝ) = b n)).card

/-- Number of squarefree `n < N`, i.e. those with `μ n ≠ 0`. -/
def squarefreeCount (N : ℕ) : ℕ :=
  ((range N).filter (fun n => ArithmeticFunction.moebius n ≠ 0)).card

/-- Any ±1-valued predictor produced by a zero-entropy topological dynamical system
guesses the sign of `μ(n)` correctly on exactly half of the squarefree `n < N`, up to `o(N)`. -/
def Result : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] (T : X → X),
    Continuous T →
    Dynamics.coverEntropy T Set.univ = 0 →
    ∀ (f : X → ℝ), Continuous f → (∀ y, f y = 1 ∨ f y = -1) → ∀ x : X,
      Tendsto
        (fun N : ℕ => ((agreeCount (fun n => f (T^[n] x)) N : ℝ)
            - (squarefreeCount N : ℝ) / 2) / (N : ℝ))
        atTop (𝓝 0)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches the Lean Result. Both say that A(N) − Q(N)/2 = o(N) for any continuous ±1-valued f, any continuous T with zero entropy on a compact metric X, and any starting point x. The closing line, "no deterministic zero-entropy process can predict the parity … better than a fair coin", only paraphrases the Result. It claims nothing more, so I accept it, but it is rhetoric.

- **From the wild part.** No. The Result is the hypothesis itself, cut down to ±1 observables and dressed up with a counting identity. Step 3, A(N) − Q(N)/2 = ½ Σ μ(n)b(n), is a short finite identity (it only checks the cases of μ(n) and b(n)). So the Result just says "(1/N) Σ μ(n) f(Tⁿx) → 0 for ±1-valued continuous f". That is Sarnak's statement for the observables that are indicator differences of clopen sets.
  - This restricted case still carries the full difficulty. Every zero-entropy system has a zero-entropy subshift extension, so the conjecture reduces to subshifts. The writeup itself admits that "the cancellation in step 4 is exactly the open content."
  - The Result does not add a new consequence. It is a special case of the hypothesis that is still about as hard as the whole conjecture, and it is used by plugging in the hypothesis directly. The hypothesis is wild, but the work done with it is trivial.

- **Novelty.** Reading Sarnak's conjecture as "μ is not predictable by a low-complexity sequence" comes from Sarnak's own motivation, and the surveys repeat it. The "guess right half the time on squarefree n" wording is just this correlation statement rewritten with the identity 1[μ=b] − ½·1[μ≠0] = ½μb. My search found the reduction to zero-entropy subshifts and the standard statements of the conjecture. I did not find this exact counting wording anywhere, but there is nothing new in it beyond the rewrite.

- **Verdict:** not worth keeping. It is a restatement of the hypothesis with a cosmetic identity on top.

Searches: one standard web search on Sarnak's conjecture, the zero-entropy subshift reduction, and ±1 sign prediction.

Sources:
- [Reducing the Sarnak Conjecture to Toeplitz systems (arXiv 1908.07554)](https://arxiv.org/pdf/1908.07554)
- [Arbitrarily slow decay in the Möbius disjointness conjecture (arXiv 2202.09491)](https://arxiv.org/pdf/2202.09491)
- [Substitutions and Möbius disjointness (arXiv 1507.01123)](https://arxiv.org/pdf/1507.01123)
- [Sarnak's conjecture for a class of rank-one subshifts (AMS)](https://www.ams.org/bproc/2022-09-42/S2330-1511-2022-00148-2/viewer)
- [NSF PAR paper on log-averaged Sarnak](https://par.nsf.gov/servlets/purl/10547403)
- [Survey, arXiv 1710.04039](https://arxiv.org/pdf/1710.04039)
