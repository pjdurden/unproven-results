# Sarnak's conjecture implies that the Möbius function averages to zero against every periodic sequence

- Hypothesis: #98 Sarnak Mobius disjointness conjecture ([file](../../hypotheses/098-sarnak-mobius-disjointness-conjecture.md), [Lean](../../formal/H098.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [098-sarnak-s-conjecture-implies-that-the-m-bius-function-average-try1.lean](098-sarnak-s-conjecture-implies-that-the-m-bius-function-average-try1.lean)

## Result
Let `a : ℕ → ℝ` be periodic with some period `q > 0`, so `a (n + q) = a n` for all `n`. Then

  (1/N) · Σ_{n<N} μ(n) a(n) → 0 as N → ∞.

Two special cases stand out:
- **Constant sequence.** With `a ≡ 1`, the result says the Mertens function satisfies M(N) = o(N). This is equivalent to the prime number theorem.
- **Residue classes.** With `a` the indicator of the residue class `r mod q`, it says Σ_{n<N, n ≡ r (mod q)} μ(n) = o(N). This is the Möbius form of the prime number theorem in arithmetic progressions.

## How it follows from the hypothesis
1. **Finite systems have zero entropy.** Take any finite metric space `X` and any map `T`, and fix an entourage `U`. Each point lies in its own dynamical `U`-ball, because `U` contains the diagonal. So `Finset.univ` is a dynamical `(U, n)`-cover for every `n`, and therefore `coverMincard T univ U n ≤ |X|`.
2. **The entropy bound.** From step 1, `log(coverMincard)/n ≤ log|X|/n`. The right side tends to `0` in `EReal`, so the limsup that defines `coverEntropyEntourage` is at most `0`. Taking the supremum over entourages gives entropy at most `0`. Entropy is always at least `0`, so it equals `0`.
3. **The rotation system.** Let `Cyc q` be a copy of `Fin q`. It carries no inherited topology, only the metric induced by the injective map `i ↦ (i : ℝ)`. It is finite and T1, so its topology is discrete and every map on it is continuous. The rotation `rot : i ↦ (i + 1) mod q` satisfies `rot^[n] 0 = n mod q` by induction.
4. **Apply the hypothesis.** Use the system `(Cyc q, rot)`, the observable `f i = a i`, and the start point `0`. This gives `(1/N) Σ μ(n) a(n mod q) → 0`.
5. **Remove the `mod q`.** Periodicity gives `a (m + q·k) = a m` by induction on `k`, so `a (n mod q) = a n`. The two averaged sums are equal term by term, so the limit carries over.

## Why the hypothesis is needed
Even the case `a ≡ 1` is M(N) = o(N), which is equivalent to the prime number theorem. The general periodic case contains the prime number theorem in arithmetic progressions, stated for μ. Mathlib proves neither of these.

The steps above only check that the finite rotation is a valid input to the conjecture: it has zero entropy, it is continuous, and its orbit reproduces `a`. The cancellation in the sum comes entirely from the conjecture.

```lean
open Filter Topology Finset

/-- The Möbius function is asymptotically orthogonal to every periodic real sequence. -/
def Result : Prop :=
  ∀ (q : ℕ) (a : ℕ → ℝ), 0 < q → (∀ n, a (n + q) = a n) →
    Tendsto
      (fun N : ℕ => (1 / (N : ℝ)) *
        ∑ n ∈ range N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * a n)
      atTop (𝓝 0)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim states exactly what Result says: for any real sequence with period q > 0, (1/N)·Σ_{n<N} μ(n)a(n) → 0. The side remarks are correct and claim nothing extra. The a ≡ 1 case, M(N) = o(N), is equivalent to the prime number theorem. The residue-class case is the Möbius form of the prime number theorem in arithmetic progressions.
- **From the wild part.** The hypothesis is only used in a trivial, instantiated way. The proof plugs in a finite cyclic rotation, which is the simplest zero-entropy system there is. That makes Result a special case of Sarnak's conjecture, not a consequence of its open part. The writeup admits it: the only work is checking that a finite rotation is a valid input.
- **The Result is already a theorem.** Möbius disjointness from periodic sequences is equivalent to the prime number theorem in arithmetic progressions, proved over a century ago. Davenport's theorem goes further and covers all rotations, finite or not. The standard Sarnak surveys list this as the known base case. The idea that "the cancellation in the sum comes entirely from the conjecture" is wrong. The cancellation comes from the prime number theorem in arithmetic progressions, which Mathlib lacks. Mathlib missing a known theorem does not make the conjecture necessary for it. Routing it through an open conjecture adds nothing mathematically.
- **Verdict.** Not worth keeping. It is a known theorem, here obtained by specialising an open conjecture to its trivial case.
- **Search.** I ran one web search: "Sarnak Möbius disjointness periodic sequences PNT in APs finite rotation".

Sources:
- [Sarnak's Conjecture ,  what's new (arXiv 1710.04039)](https://arxiv.org/pdf/1710.04039)
- [Sarnak's Conjecture from the Ergodic Theory Point of View (arXiv 2009.04757)](https://arxiv.org/pdf/2009.04757)
- [arXiv 1704.03506](https://arxiv.org/abs/1704.03506v2)
- [arXiv 1810.07360](https://www.arxiv.org/pdf/1810.07360)
- [Substitutions and Möbius disjointness (arXiv 1507.01123)](https://ar5iv.arxiv.org/html/1507.01123)
