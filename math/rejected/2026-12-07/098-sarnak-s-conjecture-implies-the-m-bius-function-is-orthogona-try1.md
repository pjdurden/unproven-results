# Sarnak's conjecture implies the Möbius function is orthogonal to every periodic sequence

- Hypothesis: #98 Sarnak Mobius disjointness conjecture ([file](../../hypotheses/098-sarnak-mobius-disjointness-conjecture.md), [Lean](../../formal/H098.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [098-sarnak-s-conjecture-implies-the-m-bius-function-is-orthogona-try1.lean](098-sarnak-s-conjecture-implies-the-m-bius-function-is-orthogona-try1.lean)

## Result

For every period q ≥ 1 and every real sequence c with c(n+q) = c(n) for all n,

(1/N) ∑_{n<N} μ(n) c(n) → 0.

Take c to be the indicator of a residue class a mod q. Then the result says the Möbius function has mean zero on every arithmetic progression. Below N, the number of n ≡ a (mod q) with μ(n) = 1 and the number with μ(n) = −1 differ by o(N). This is as strong as the prime number theorem in arithmetic progressions.

## How it follows from the hypothesis

1. **A finite metric space has zero entropy** (`coverEntropy_finite_eq_zero`). Let X be a finite, nonempty metric space and T any self-map. Fix an entourage U. Every entourage contains the diagonal, so each point lies in its own dynamical ball of every length n. So the set of all points is a dynamical (U, n)-cover, and `coverMincard T univ U n ≤ |X|` for every n.
2. The logarithm is monotone, and in EReal, dividing by n ≥ 0 preserves order. So log(coverMincard n)/n ≤ log|X|/n. Since log|X| is a finite real, log|X|/n → 0. Taking the limsup gives entropy ≤ 0 for each U. Taking the supremum over U gives coverEntropy ≤ 0.
3. Entropy is nonnegative on a nonempty set, so it equals 0.
4. **The model system.** Let X = {0, …, q−1} be a subspace of ℕ with the metric it inherits from ℕ, and let T(i) = (i+1) mod q. X is finite, so it is compact. Its topology is discrete, so T and the observable f(i) = c(i) are continuous. By steps 1 to 3, the system has zero entropy.
5. By induction, Tⁿ(0) = n mod q.
6. By periodicity, c(n mod q) = c(n). The proof does induction on the multiple of q, then writes n = n mod q + q⌊n/q⌋. So f(Tⁿ 0) = c(n).
7. Apply the hypothesis to (X, T, f, x = 0). Rewrite each summand using step 6. This gives (1/N) ∑ μ(n) c(n) → 0.

## Why the hypothesis is needed

Take c constant. Then the result says ∑_{n<N} μ(n) = o(N), which is equivalent to the prime number theorem, and Mathlib does not have the prime number theorem. For general periodic c, such as the indicator of a residue class, the result forces μ twisted by every Dirichlet character to have mean zero. That requires L(s, χ) to have no zeros on the whole line Re s = 1. This is much stronger than L(1, χ) ≠ 0, which is all that Dirichlet's theorem uses. In the proof, all of the analytic input comes from the hypothesis, applied to a finite cyclic rotation. The only part proved from scratch is the dynamical fact that a finite system has zero entropy.

```lean
open Filter Topology Finset

/-- The Möbius function is asymptotically orthogonal to every periodic real sequence:
for every period `q ≥ 1` and every `q`-periodic `c : ℕ → ℝ`,
`(1/N) ∑_{n<N} μ(n) c(n) → 0`. In particular `μ` has mean zero along every
arithmetic progression. -/
def Result : Prop :=
  ∀ (q : ℕ), 0 < q → ∀ c : ℕ → ℝ, (∀ n, c (n + q) = c n) →
    Tendsto
      (fun N : ℕ => (1 / (N : ℝ)) *
        ∑ n ∈ range N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * c n)
      atTop (𝓝 0)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: Not worth keeping.

**Match.** The English statement is accurate. Its gloss on what Result means is also accurate: mean zero on every residue class, and orthogonality to every q-periodic real sequence. Lean's μ(0)=0 makes no difference. The trouble is the framing. "Why the hypothesis is needed" mixes up "Mathlib lacks the prime number theorem" with "this needs the wild hypothesis." Mathematically, Result does not need it.

**From the wild part.** Result is a classical theorem. Orthogonality of Möbius to periodic sequences is equivalent to the prime number theorem in arithmetic progressions. Equivalently, it says L(s,χ) has no zeros on Re s = 1. De la Vallée Poussin and Landau proved this over a hundred years ago. The hypothesis is applied only to the cyclic rotation i ↦ i+1 on ℤ/qℤ. That is the most trivial instance of Sarnak's conjecture, and the literature lists it as the first known case, not a consequence of the conjecture. Sarnak's conjecture is used here as a stand-in for analytic number theory that Mathlib doesn't have yet. The only work done from scratch is showing that a finite system has zero entropy, which is routine. So this is a special case of the hypothesis. The heavier parts of the conjecture (zero entropy in general, deterministic sequences) are never used.

**Searches.** One query: "Sarnak Möbius disjointness periodic sequences prime number theorem arithmetic progressions rotations known cases". The results say that disjointness of μ from periodic functions is equivalent to the prime number theorem in arithmetic progressions. They also say that the case X = ℤ/kZ with Tx = x+1 is a known case, equivalent to the Dirichlet / prime-number-theorem-in-progressions input. Davenport's theorem goes further and gives orthogonality to all rotations. I only saw search snippets and didn't read the full papers.
- https://arxiv.org/pdf/1710.04039 (Ferenczi–Kułaga-Przymus–Lemańczyk, "Sarnak's Conjecture – what's new")
- https://ar5iv.labs.arxiv.org/html/1710.04039
- https://www.dmg.tuwien.ac.at/drmota/survey.pdf
- https://pdf.arxiv.org/pdf/2202.09491
- https://dx.doi.org/10.1007/978-3-319-74908-2_11
- https://www.arxiv.org/pdf/1810.07360
- https://arxiv.org/pdf/1704.03506v1
- https://arxiv.org/pdf/2006.07646v1
- https://www.cambridge.org/core/product/50468D11432E7EC559DD34F716ACB708/core-reader
- https://www.ams.org/bproc/2022-09-42/S2330-1511-2022-00148-2/viewer
