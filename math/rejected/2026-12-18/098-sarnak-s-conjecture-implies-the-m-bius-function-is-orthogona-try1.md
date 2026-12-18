# Sarnak's conjecture implies the Möbius function is orthogonal to every periodic sequence

- Hypothesis: #98 Sarnak Mobius disjointness conjecture ([file](../../hypotheses/098-sarnak-mobius-disjointness-conjecture.md), [Lean](../../formal/H098.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [098-sarnak-s-conjecture-implies-the-m-bius-function-is-orthogona-try1.lean](098-sarnak-s-conjecture-implies-the-m-bius-function-is-orthogona-try1.lean)

## Result
Let `g : ℕ → ℝ` be periodic, meaning there is some `q > 0` with `g(n+q) = g(n)` for all `n`. Then

  (1/N) ∑_{n<N} μ(n) g(n) → 0.

Three special cases:
- **`q = 1`:** μ has mean zero. This statement is equivalent to the Prime Number Theorem.
- **`g` is the indicator of a residue class `a mod q`:** μ has mean zero along every arithmetic progression.
- **`g(n) = cos(2π a n / q)`:** μ is orthogonal to every rational additive character.

## How it follows from the hypothesis
1. **Finite systems have zero entropy.** Let `X` be a finite metric space and `T` any map on it. Fix an entourage `U` and a time `n`. Every diagonal pair `(y, y)` lies in the dynamical entourage. So `X` is itself a dynamical `(U, n)` cover, and the minimal cover size is at most `|X|`.
2. Step 1 gives `log(coverMincard n)/n ≤ log|X|/n` for every `n`, and the right side tends to `0` in `EReal`. Each entourage entropy is a limsup, so each one is at most `0`, and so is their supremum. Entropy is nonnegative on a nonempty set, so it equals `0`.
3. **Encode the periodic sequence.** Let `Cyc q` be a copy of `Fin q` with the metric pulled back from `ℝ`, and let `T(i) = (i+1) mod q` be the rotation. The space is finite and T1, so it is discrete. That makes it compact and makes every map on it continuous. By induction, `T^n(0) = n mod q`.
4. Take the observable `f(i) = g(i)`. It is continuous because the space is discrete. Periodicity gives `g(n mod q) = g(n)`, so `f(T^n 0) = g(n)`.
5. Apply the hypothesis to `(Cyc q, T, f, 0)`, with step 2 supplying the zero-entropy condition. Then rewrite the summand using step 4.

## Why the hypothesis is needed
The case `g ≡ 1` alone says `∑_{n<N} μ(n) = o(N)`. That statement is equivalent to the Prime Number Theorem, which Mathlib does not prove. The residue-class cases are equivalent to the Prime Number Theorem in arithmetic progressions. In this proof, all of the cancellation comes from the hypothesis, applied to the finite zero-entropy rotations built in steps 1 to 4.

```lean
open Filter Topology Finset

/-- The Möbius function is asymptotically orthogonal to every periodic real sequence. -/
def Result : Prop :=
  ∀ (g : ℕ → ℝ) (q : ℕ), 0 < q → (∀ n, g (n + q) = g n) →
    Tendsto
      (fun N : ℕ => (1 / (N : ℝ)) *
        ∑ n ∈ range N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * g n)
      atTop (𝓝 0)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: Not worth keeping. The Lean Result matches the English claim: Möbius has mean zero against every real periodic sequence. The comments that q=1 is the Prime Number Theorem (PNT) and that the residue-class cases are PNT in arithmetic progressions are side remarks, not extra claims.

The Result is an old theorem. It follows directly from PNT in arithmetic progressions, which gives Σ_{n≤N, n≡a mod q} μ(n) = o(N) for each residue class. A periodic g is a finite linear combination of residue-class indicators, so the Result follows. Davenport's 1937 estimate gives even more: orthogonality to all of e(nα). This is standard number theory and does not depend on Sarnak.

The proof uses the hypothesis only on trivial cases, namely finite cyclic rotations, which have zero entropy for free. That is a special case of the conjecture's standard "known baseline" class, not its open part. Surveys of Sarnak's conjecture list Möbius orthogonality to periodic sequences, and the PNT as the constant case, as the trivially known starting point: "μ is aperiodic, whence orthogonal to all periodic sequences."

The note that "Mathlib lacks PNT" is a limitation of the library, not evidence that the result rests on the wild hypothesis. The hypothesis is only standing in for a theorem that has been known since around 1900.

Search: "Sarnak conjecture periodic sequences Möbius orthogonal prime number theorem arithmetic progressions". Sources:
- [Sarnak's Conjecture – what's new (Ferenczi–Kułaga-Przymus–Lemańczyk)](https://arxiv.org/pdf/1710.04039) / [ar5iv](https://ar5iv.labs.arxiv.org/html/1710.04039)
- [Sarnak's Conjecture from the Ergodic Theory Point of View](https://arxiv.org/pdf/2009.04757)
- [arXiv 2202.09491](https://pdf.arxiv.org/pdf/2202.09491)
- [arXiv 1704.03506](https://arxiv.org/pdf/1704.03506v1)
- [arXiv 2006.07646](https://arxiv.org/pdf/2006.07646v1)
