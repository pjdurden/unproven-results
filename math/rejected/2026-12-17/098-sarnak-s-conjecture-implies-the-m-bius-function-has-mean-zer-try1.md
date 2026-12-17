# Sarnak's conjecture implies the Möbius function has mean zero on every arithmetic progression

- Hypothesis: #98 Sarnak Mobius disjointness conjecture ([file](../../hypotheses/098-sarnak-mobius-disjointness-conjecture.md), [Lean](../../formal/H098.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [098-sarnak-s-conjecture-implies-the-m-bius-function-has-mean-zer-try1.lean](098-sarnak-s-conjecture-implies-the-m-bius-function-has-mean-zer-try1.lean)

## Result
For every modulus q ≥ 1 and every residue a,

(1/N) · Σ_{n < N, n ≡ a (mod q)} μ(n) → 0 as N → ∞.

So in every residue class, squarefree numbers with an even number of prime factors and squarefree numbers with an odd number have the same asymptotic density. With q = 1 this says the Mertens function M(N) = Σ_{n<N} μ(n) is o(N). That statement is known to be equivalent to the Prime Number Theorem.

## How it follows from the hypothesis
1. **A finite system has zero entropy.** Let X be a finite nonempty metric space and T any self-map. Fix an entourage U and a time n. Every entourage contains the diagonal, so (y, y) lies in the dynamical entourage of U at time n. So the whole space, taken as a Finset, is a (U, n) dynamical cover, and `coverMincard T univ U n ≤ card X`.
2. **Take logarithms.** `ENNReal.log` is monotone, so log(coverMincard)/n ≤ L/n, where L = log(card X). L is a finite real number because card X is neither 0 nor infinite.
3. **The entropy is 0.** In EReal, L/n → 0, because c/n → 0 in ℝ and the coercion ℝ → EReal is continuous. So each `coverEntropyEntourage` is a limsup bounded above by 0. Taking the supremum over entourages gives `coverEntropy T univ ≤ 0`. `coverEntropy_nonneg` gives the reverse inequality, so the entropy equals 0.
4. **The system.** Let X = {n : ℕ // n < q}. It is a finite discrete subspace of ℕ, so it is a compact metric space. Let T be the rotation x ↦ (x + 1) mod q. T is continuous because the space is discrete, and by step 3 it has zero entropy.
5. **The orbit.** By induction, Tⁿ(0) = n mod q, using (k mod q + 1) mod q = (k + 1) mod q.
6. **Apply the hypothesis.** Take the observable f(x) = 1 if x = a and 0 otherwise. It is continuous because the space is discrete. The hypothesis gives (1/N) Σ_{n<N} μ(n) f(Tⁿ 0) → 0. By step 5, f(Tⁿ 0) is the indicator of n ≡ a (mod q). Rewriting with `Finset.sum_filter` turns the sum into the restricted Möbius sum.

## Why the hypothesis is needed
For q = 1 the result says M(N) = o(N). That is equivalent to the Prime Number Theorem. The general case implies the Möbius form of the Prime Number Theorem in arithmetic progressions. None of these is in Mathlib. Elementary arguments only give |M(N)| ≤ N, and no elementary manipulation of μ produces cancellation in M(N). In the proof, all of that cancellation comes from the hypothesis applied to the zero-entropy rotation. The remaining steps only compute the entropy and the orbit.

```lean
open Filter Topology Finset

/-- The Möbius function has mean zero along every residue class modulo every `q ≥ 1`. -/
def Result : Prop :=
  ∀ q a : ℕ, 0 < q →
    Tendsto (fun N : ℕ => (1 / (N : ℝ)) *
      ∑ n ∈ (range N).filter (fun n => n % q = a), ((ArithmeticFunction.moebius n : ℤ) : ℝ))
      atTop (𝓝 0)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match:** The English claim states what Result says. Lean allows any `a : ℕ`, but when a ≥ q the filtered set is empty and the statement holds trivially, so it is harmless. The remarks about PNT and parity density are only commentary.
- **From the wild part:** It does not rest on it. The hypothesis is used only for its easiest case: a finite system, the rotation on ℤ/q. That case is a known theorem, not the open part of Sarnak's conjecture. Möbius disjointness from periodic sequences is equivalent to the Prime Number Theorem in arithmetic progressions, which has been proved: Σ_{n≤N, n≡a (q)} μ(n) = o(N), and this follows from Dirichlet characters plus the non-vanishing of L(1,χ). Result is therefore known mathematics. The hypothesis only stands in for a classical theorem that Mathlib doesn't have yet. The "Why the hypothesis is needed" section admits this: it is about what Mathlib lacks, not about anything open. The only original work is showing that finite systems have zero entropy, which is routine.
- **Novelty:** The literature says outright that the finite (periodic) case of Sarnak's conjecture is equivalent to PNT in arithmetic progressions, and the constant case to the ordinary PNT. This is the standard first remark in surveys, including the source the hypothesis cites.
- **Searches:** "Sarnak Möbius disjointness periodic sequences equivalent prime number theorem arithmetic progressions." Sources: [Ferenczi–Kułaga-Przymus–Lemańczyk, Sarnak's Conjecture: what's new (arXiv:1710.04039)](https://ar5iv.labs.arxiv.org/html/1710.04039), [Arbitrarily slow decay in the Möbius disjointness conjecture](https://ar5iv.labs.arxiv.org/html/2202.09491), [arXiv:1810.07360](https://www.arxiv.org/pdf/1810.07360), [arXiv:1509.03183](https://arxiv.org/pdf/1509.03183), [FeKuLe survey PDF](https://www-users.mat.umk.pl/~mlem/files/FeKuLe.pdf).
- **Verdict:** Not worth keeping. It is a special case of the hypothesis whose conclusion is a classical theorem.
