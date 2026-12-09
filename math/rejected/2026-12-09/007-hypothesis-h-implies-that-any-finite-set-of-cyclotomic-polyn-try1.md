# Hypothesis H implies that any finite set of cyclotomic polynomials is simultaneously prime infinitely often

- Hypothesis: #7 Schinzel's hypothesis H ([file](../../hypotheses/007-schinzel-s-hypothesis-h.md), [Lean](../../formal/H007.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [007-hypothesis-h-implies-that-any-finite-set-of-cyclotomic-polyn-try1.lean](007-hypothesis-h-implies-that-any-finite-set-of-cyclotomic-polyn-try1.lean)

## Result
Take any finite set N of natural numbers, all at least 2. Then there are infinitely many natural numbers m at which every cyclotomic value Φ_k(m), for k ∈ N, is a positive prime at the same time.

Some special cases:
- N = {4} gives infinitely many primes of the form m² + 1 (Landau's fourth problem).
- N = {3} gives infinitely many primes of the form m² + m + 1.
- N = {2, 4, 3} gives infinitely many m for which m + 1, m² + 1 and m² + m + 1 are all prime.

## How it follows from the hypothesis
1. Fix N with every k ∈ N at least 2. Let S be the image of N under k ↦ Φ_k, viewed as a finite set of polynomials in ℤ[X].
2. Each member Φ_k of S is irreducible in ℤ[X]. Mathlib proves this as `cyclotomic.irreducible`, which needs k > 0.
3. Each Φ_k is monic (`cyclotomic.monic`), so its leading coefficient is 1, which is positive.
4. There is no fixed prime divisor. For k > 1 the constant term of Φ_k is 1 (`cyclotomic_coeff_zero`), so each Φ_k(0) = 1. The product of the members of S therefore takes the value 1 at 0, and no prime p divides 1.
5. Hypothesis H now says the set of n at which every f ∈ S is a positive prime is infinite. Every such n is also in the Result's set, because each Φ_k with k ∈ N belongs to S. An infinite set contained in the Result's set makes that set infinite too.

## Why the hypothesis is needed
Whenever N contains a k ≥ 3, Φ_k has degree at least 2. Even a single such polynomial taking infinitely many prime values is an open problem; the smallest case, m² + 1, is Landau's problem. Asking for several of them to be prime at the same m goes further still. The only cases settled without the hypothesis are the trivial ones: N empty, or N = {2}, which reduces to there being infinitely many primes. What Hypothesis H supplies is that, once steps 2 to 4 rule out every local obstruction, the values really do become prime together infinitely often.

```lean
/-- For every finite set `N` of indices `k ≥ 2`, there are infinitely many natural numbers `m`
at which all cyclotomic values `Φ_k(m)`, `k ∈ N`, are simultaneously positive primes. -/
def Result : Prop :=
  ∀ N : Finset ℕ, (∀ k ∈ N, 2 ≤ k) →
    Set.Infinite {m : ℕ | ∀ k ∈ N,
      0 < (Polynomial.cyclotomic k ℤ).eval (m : ℤ) ∧
        Prime ((Polynomial.cyclotomic k ℤ).eval (m : ℤ))}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match:** The English statement says the same thing as `Result`: for any finite N with every k ≥ 2, infinitely many natural m make every Φ_k(m) a positive prime at once. The special cases are correct: Φ_4 = m²+1, Φ_3 = m²+m+1, Φ_2 = m+1. The empty-N case is also fine, since then the set is all of ℕ, which is infinite.
- **From wild:** `Result` is just Hypothesis H applied to one family of polynomials, the cyclotomic ones. Steps 2 to 4 check the conditions H needs using ordinary Mathlib facts: the polynomials are irreducible, monic, and equal 1 at 0, so nothing like a fixed prime divisor can block them. Step 5 then applies H directly. No real argument sits on top of the hypothesis. The result does depend on the open part of H, but it is a special case of H, and the rules say to answer NO for that.
- **Novelty:** This is a standard example. Wikipedia's Bunyakovsky conjecture page already says the cyclotomic polynomials meet Bunyakovsky's conditions and so should take infinitely many prime values. Asking for several of them to be prime at the same m is the routine multi-polynomial version that H covers. Only N ⊆ {2} is proved without the hypothesis (Euclid/Dirichlet). The search was "Schinzel hypothesis H cyclotomic polynomials Φ_n(m) prime infinitely often". Pollack also applies H to Φ_m directly in his work on Murty's theorem.
- **Verdict:** Not worth keeping. It is a textbook special case that adds nothing.

Sources:
- [Bunyakovsky conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Bunyakovsky_conjecture)
- [Schinzel's hypothesis H (Wikipedia)](https://en.wikipedia.org/wiki/Schinzel%27s_hypothesis_H)
- [Hypothesis H (Prime Glossary)](https://primes.utm.edu/glossary/xpage/HypothesisH.html)
- [arXiv 1110.2952](https://arxiv.org/pdf/1110.2952)
