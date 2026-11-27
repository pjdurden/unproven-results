# Möbius sums along every residue class are o(N)

- Hypothesis: #98 Sarnak Mobius disjointness conjecture ([file](../../hypotheses/098-sarnak-mobius-disjointness-conjecture.md), [Lean](../../formal/H098.lean))
- Date: 2026-11-26
- Status: REJECTED
- Lean: [098-m-bius-sums-along-every-residue-class-are-o-n-try1.lean](098-m-bius-sums-along-every-residue-class-are-o-n-try1.lean)

## Result
For every modulus q ≥ 1 and every residue a,

  (1/N) · Σ_{n < N, n ≡ a (mod q)} μ(n) → 0  as N → ∞.

When q = 1 and a = 0 this says M(N) = Σ_{n<N} μ(n) = o(N), which is equivalent to the Prime Number Theorem. For general q it says that μ cancels along every arithmetic progression. That is about as strong as the Prime Number Theorem in arithmetic progressions.

## How it follows from the hypothesis
1. **Every self-map of a finite set has zero topological entropy.** Let X be a finite metric space, T : X → X any map, and U an entourage. U contains the diagonal, so (x, x) lies in the dynamical entourage for every n. So each point lies in its own dynamical ball, and the whole finite set is a dynamical (U, n)-cover. Hence coverMincard(T, U, n) ≤ |X| for every n.
2. **So the growth rate is zero.** log(coverMincard)/n ≤ log|X|/n, and log|X|/n → 0 in EReal. The limsup is therefore ≤ 0 for every entourage, so coverEntropy ≤ 0. Entropy is always ≥ 0, so it equals 0.
3. **The cyclic system.** Let X = {0, ..., q-1} ⊆ ℕ with the metric it inherits from ℕ, let T(i) = (i+1) mod q, and start at 0. X is finite and discrete, so it is compact and every map on it is continuous. By step 2 its entropy is zero.
4. **The orbit.** By induction, Tⁿ(0) = n mod q.
5. **The observable.** Let c(n) = 1 if n mod q = a and 0 otherwise, and let f(i) = c(i). Since c is q-periodic, f(Tⁿ0) = c(n mod q) = c(n).
6. **Apply the hypothesis.** It gives (1/N) Σ_{n<N} μ(n)c(n) → 0. Rewriting Σ μ(n)c(n) as a sum over the filtered range gives the Result.

## Why the hypothesis is needed
The case q = 1 is M(N) = o(N), which is equivalent to the Prime Number Theorem. For general q the Result is on the level of the Prime Number Theorem in arithmetic progressions. Mathlib proves neither of these. Both need analytic input: ζ and the Dirichlet L-functions must not vanish on Re s = 1, and a Tauberian argument must turn that into the estimate. Mathlib's elementary facts about μ do not get there. In this derivation every piece of arithmetic content comes from the hypothesis. The rest is dynamics bookkeeping: finite systems have zero entropy, the cyclic shift's orbit is n mod q, and c is periodic.

```lean
open Filter Topology Finset

/-- The Möbius function has mean zero along every residue class:
for `q ≥ 1` and any `a`, `(1/N) ∑_{n < N, n ≡ a mod q} μ(n) → 0`. -/
def Result : Prop :=
  ∀ (q a : ℕ), 0 < q →
    Tendsto
      (fun N : ℕ => (1 / (N : ℝ)) *
        ∑ n ∈ (range N).filter (fun n => n % q = a), ((ArithmeticFunction.moebius n : ℤ) : ℝ))
      atTop (𝓝 0)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement, (1/N)·Σ_{n<N, n≡a mod q} μ(n) → 0 for all q ≥ 1 and all a, matches the Lean `Result` exactly. If a ≥ q, the filtered sum is empty, so that case holds trivially, which is harmless. At N = 0, Lean defines 1/0 as 0, which is also harmless. The extra commentary ("equivalent to PNT", "about as strong as PNT in APs") goes slightly beyond the formal statement, but it doesn't change what the claim says.
- **Not from the wild part.** The derivation uses the hypothesis only for finite, periodic systems: the cyclic shift on ℤ/q with an indicator observable. That is the most trivial special case of Sarnak's conjecture, and it is a known theorem. Möbius disjointness from periodic sequences is classically equivalent to the prime number theorem in arithmetic progressions, which Landau and Walfisz proved unconditionally. The zero-entropy content, the part that makes the conjecture wild, is never used. The Result is a known theorem routed through a decorative instance of the hypothesis. The claim that "every piece of arithmetic content comes from the hypothesis" only reflects a gap in Mathlib, not a mathematical dependence. The only real content is the dynamics bookkeeping, such as the lemma that finite systems have zero entropy.
- **Novelty.** The literature routinely states this equivalence: the finite-X or periodic case of Sarnak's conjecture is PNT in APs, and f ≡ 1 is PNT. Tao's Sarnak survey (the source cited) and the papers below say so explicitly. Search used: "Sarnak Möbius disjointness periodic sequences equivalent prime number theorem arithmetic progressions."
- **Verdict:** Not worth keeping. The Result is a known theorem obtained from a trivial special case of the hypothesis.

Sources:
- [Tao, Sarnak's Conjecture survey (arXiv 1710.04039)](https://ar5iv.labs.arxiv.org/html/1710.04039)
- [arXiv 1810.07360 (rigid systems / asymptotically periodic functions)](https://www.arxiv.org/pdf/1810.07360)
- [arXiv 1509.03183](https://arxiv.org/pdf/1509.03183)
- [Algom–Wang, Arbitrarily slow decay in Möbius disjointness (arXiv 2202.09491)](https://ar5iv.labs.arxiv.org/html/2202.09491)
- [Ferenczi–Kułaga-Przymus–Lemańczyk survey](https://www-users.mat.umk.pl/~mlem/files/FeKuLe.pdf)
- [arXiv 2509.17474](https://arxiv.org/pdf/2509.17474)
