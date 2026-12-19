# The Möbius function is orthogonal to every periodic sequence

- Hypothesis: #98 Sarnak Mobius disjointness conjecture ([file](../../hypotheses/098-sarnak-mobius-disjointness-conjecture.md), [Lean](../../formal/H098.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [098-the-m-bius-function-is-orthogonal-to-every-periodic-sequence-try1.lean](098-the-m-bius-function-is-orthogonal-to-every-periodic-sequence-try1.lean)

## Result
Take any period q ≥ 1 and any real sequence c with c(n+q) = c(n) for all n. Then

(1/N) · Σ_{n<N} μ(n) c(n) → 0.

So the Möbius function has mean zero along every arithmetic progression n ≡ a (mod q), and it is uncorrelated with every periodic pattern. The case q = 1 says the Mertens function satisfies M(N) = o(N), which is equivalent to the prime number theorem. The general case is at the level of the prime number theorem in arithmetic progressions.

## How it follows from the hypothesis
1. **A finite-orbit system.** Let X = {0, 1, …, q−1}, with the metric it inherits from ℕ. X is finite, so it is compact. X is discrete, so every map out of X is continuous. Let T be the cyclic step T(m) = (m+1) mod q.
2. **The orbit of 0 runs through the residues.** By induction, Tⁿ(0) = n mod q. The induction step uses (n mod q + 1) mod q = (n+1) mod q.
3. **A single point has zero entropy.** Take any entourage U and any time n. The point x is (n,U)-close to itself, because U contains the diagonal. So {x} covers itself, and the minimal cover size is at most 1. Any cover of {x} is nonempty, so the size is also at least 1. The size is therefore exactly 1. The exponential growth rate of the constant sequence 1 is 0, so for every U the entropy at scale U is 0. Taking the supremum over U gives coverEntropy T {x} = 0.
4. **A finite space has zero entropy.** The whole space is the finite union of its singletons. The cover entropy of a finite union is the supremum of the entropies of the pieces. By step 3 every piece has entropy 0, so coverEntropy T univ = 0.
5. **Apply Sarnak's conjecture.** Use the system (X, T), the observable f(m) = c(m) and the starting point 0. The hypothesis gives (1/N) Σ μ(n) f(Tⁿ0) → 0.
6. **Back to c.** By step 2, f(Tⁿ0) = c(n mod q). By periodicity, c(n mod q) = c(n), because c(m + qk) = c(m) by induction on k. So the averaged sum from step 5 is exactly the one in the Result.

## Why the hypothesis is needed
The case q = 1 alone is the statement Σ_{n<N} μ(n) = o(N), which is equivalent to the prime number theorem. The general case needs the prime number theorem in arithmetic progressions, which uses Dirichlet characters and the non-vanishing of L(1+it, χ). None of this follows from elementary facts about μ.

In the derivation, Sarnak's conjecture supplies all of the analytic number theory. The rest of the work is checking that a finite cyclic system meets the conjecture's conditions. That means computing its topological entropy, which is zero, in Mathlib's framework.

```lean
open Filter Topology Finset

/-- The Möbius function is asymptotically orthogonal to every periodic real sequence. -/
def Result : Prop :=
  ∀ q : ℕ, 0 < q → ∀ c : ℕ → ℝ, (∀ n, c (n + q) = c n) →
    Tendsto
      (fun N : ℕ => (1 / (N : ℝ)) *
        ∑ n ∈ range N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * c n)
      atTop (𝓝 0)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English statement says what Result says and no more. For any period q ≥ 1 and any real q-periodic c, (1/N)·Σ_{n<N} μ(n)c(n) → 0. The extra remarks are consequences or context, not added claims. "Mean zero on every arithmetic progression" is the case where c is the indicator of a residue class. "q = 1 is M(N) = o(N), equivalent to PNT" is standard and correct.
- **FROM_WILD:** NO. Result is a known theorem. It follows unconditionally from the prime number theorem in arithmetic progressions: Σ_{n≤N, n≡a (mod q)} μ(n) = o(N), which you get from Dirichlet characters and L(1+it, χ) ≠ 0. A periodic c is a finite linear combination of residue-class indicators, so the result is immediate. The hypothesis is only applied to the most trivial system it covers: a finite cyclic rotation, which is a periodic orbit. Periodic systems are the textbook "already known" base case of Sarnak's conjecture. The literature says outright that the one-point system is equivalent to PNT and that periodic systems are equivalent to PNT in progressions. So the derivation is a special case or instantiation and uses none of the open content (general zero-entropy systems). The real work in the Lean proof is bookkeeping: showing coverEntropy = 0 for a finite space in Mathlib. That may have some value as formalisation, but it says nothing about the conjecture. The write-up's own section "Why the hypothesis is needed" is misleading. The hypothesis isn't needed, because the statement is a theorem. It was just used to avoid formalising PNT in progressions.
- **NOVELTY:** Well known. Surveys list "all periodic sequences are orthogonal to μ" as a known case, reduced to sums of μ over residue classes. They also describe Sarnak's conjecture for the one-point system as equivalent to PNT.
  - Search: "Sarnak conjecture holds for periodic sequences Möbius orthogonal prime number theorem arithmetic progressions"
  - [Sarnak's Conjecture ,  what's new (arXiv 1710.04039)](https://arxiv.org/pdf/1710.04039)
  - [Sarnak's Conjecture from the Ergodic Theory Point of View (arXiv 2009.04757)](https://arxiv.org/pdf/2009.04757)
  - [Möbius orthogonality for q-semimultiplicative sequences (arXiv 1808.06196)](https://arxiv.org/pdf/1808.06196)
  - [Wabnitz thesis on Sarnak's conjecture (Leipzig)](https://www.math.uni-leipzig.de/~eisner/DA-Wabnitz-Sarnak.pdf)
  - [Monatshefte article s00605-015-0808-6](https://link.springer.com/article/10.1007/s00605-015-0808-6)
- **Verdict:** Not worth keeping as a consequence of the hypothesis. It's a known theorem, and the hypothesis is used only in its trivial periodic case.
