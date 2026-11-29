# Conditional on the sunflower conjecture: sets of integers with no r equal-gcd members have a bounded Ω-weighted sum

- Hypothesis: #59 Sunflower conjecture ([file](../../hypotheses/059-sunflower-conjecture.md), [Lean](../../formal/H059.lean))
- Date: 2026-11-29
- Status: REJECTED
- Lean: [059-conditional-on-the-sunflower-conjecture-sets-of-integers-wit-try2.lean](059-conditional-on-the-sunflower-conjecture-sets-of-integers-wit-try2.lean)

## Result

For every r there is a constant D ≥ 1 with the following property. Let N be a finite set of positive integers in which no r members have all their pairwise gcds equal. Then

  Σ_{n ∈ N} D^{-Ω(n)} ≤ 2,

where Ω(n) is the number of prime factors of n counted with multiplicity. In Lean, Ω(n) is defined as the number of prime-power divisors of n. These are the p^j with p prime and 1 ≤ j ≤ v_p(n), so the count is exactly Ω(n).

This is a Kraft-type inequality for sets of integers with no "gcd-sunflower" of size r. It covers all integers, not only squarefree ones, and it bounds all values of Ω at once. As a corollary, such a set contains at most 2D^k integers with exactly k prime factors.

## How it follows from the hypothesis

1. **Encoding.** Map n to the set P(n) of its prime-power divisors. Then |P(n)| = Ω(n) by definition. For a, b ≥ 1 we also have P(gcd(a,b)) = P(a) ∩ P(b), because a prime power q divides gcd(a,b) exactly when q divides both a and b (lemma `ppd_gcd`).
2. **Injectivity.** P is injective on positive integers. If P(m) = P(n), then every prime power dividing m divides n, so m divides n. By symmetry n divides m, so m = n (lemma `ppd_inj`, through `Nat.dvd_iff_prime_pow_dvd_dvd`, with a factorization-based fallback).
3. **Each Ω-layer is small.** Fix k and let L be the set of n ∈ N with Ω(n) = k. Then P(L) is a family of distinct k-element subsets of ℕ with |P(L)| = |L|. Suppose |L| > C^k, where C is the constant the Hypothesis gives for r. The Hypothesis then gives r members of P(L) that form a sunflower with kernel Y. Pull these back to a set T ⊆ L with |T| = r. For distinct a, b in T, step 1 gives P(gcd(a,b)) = P(a) ∩ P(b) = Y. By step 2, all pairwise gcds in T are therefore equal. This contradicts the assumption on N, so |L| ≤ C^k (lemma `layer_bound`).
4. **Splitting the sum by layer.** Grouping N by the value of Ω gives Σ_{n∈N} D^{-Ω(n)} = Σ_k |N_k| D^{-k} (lemma `fiber_sum`).
5. **Geometric bound.** Take D = 2(C+1). Then |N_k| D^{-k} ≤ (C+1)^k / (2(C+1))^k = 2^{-k}. Every partial sum of Σ 2^{-k} equals 2 − 2·2^{-n}, which is at most 2 (lemma `geom_half_le`).

## Why the hypothesis is needed

The Result implies the sunflower conjecture. Send a family of k-sets A ⊆ ℕ to the squarefree numbers ∏_{a∈A} p_a, where p_a is the a-th prime. Each image has Ω equal to k, and the gcd of two images is the product of primes indexed by A ∩ B. So a set of r of these numbers with equal pairwise gcds is exactly a sunflower of r sets. The Result then says that a family with no r-sunflower has at most 2D^k members, which is at most (2D)^k when k ≥ 1. An unconditional proof of the Result would therefore settle the Erdős–Rado conjecture.

Known unconditional bounds are of the form (O(r log k))^k. The weights D^{-k} cannot absorb that growth for any fixed D, so those bounds do not give the Result.

The integer setting is also not just the set version with new names. Integers with repeated prime factors correspond to multisets, not sets. The prime-power-divisor encoding (steps 1 and 2) is what turns gcd into intersection for them.

```lean
/-- The prime-power divisors of `n`: divisors of the form `p ^ j` with `p` prime, `j ≥ 1`. -/
def primePowDivisors (n : ℕ) : Finset ℕ := n.divisors.filter (fun d => IsPrimePow d)

/-- `bigOmega n` is the number of prime-power divisors of `n`; for `n ≥ 1` this equals
the number of prime factors of `n` counted with multiplicity. -/
def bigOmega (n : ℕ) : ℕ := (primePowDivisors n).card

/-- A set of integers in which the gcds of any two distinct members all coincide. -/
def GcdSunflower (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a ≠ b → c ≠ d → Nat.gcd a b = Nat.gcd c d

/-- For each `r` there is `D ≥ 1` such that every finite set `N` of positive integers
containing no `r` members with all pairwise gcds equal satisfies
`∑_{n ∈ N} D ^ (-Ω(n)) ≤ 2`. -/
def Result : Prop :=
  ∀ r : ℕ, ∃ D : ℕ, 0 < D ∧ ∀ N : Finset ℕ, (∀ n ∈ N, 0 < n) →
    (∀ S ⊆ N, S.card = r → ¬ GcdSunflower S) →
      ∑ n ∈ N, (1 : ℝ) / (D : ℝ) ^ bigOmega n ≤ 2
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH.** The Lean `Result` says the same thing as the English claim. I checked the small cases. For r = 0 the condition can never hold, so the statement is empty. For r = 1 the set N must be empty. For r = 2 the set N has at most one element, so the sum is at most 1. For n ≥ 1, `bigOmega` (the number of prime-power divisors) is exactly Ω(n). The Lean `Hypothesis` is a faithful version of Erdős–Rado. The "at most 2D^k" corollary in the English text follows directly from the sum bound, so it does not claim more.

**FROM_WILD: NO, because the Result is a restatement.** The writeup proves this itself: the Result implies the sunflower conjecture through squarefree numbers, and the hypothesis implies the Result through prime-power divisors. The two statements are equivalent up to the constant. The extra parts are routine:
- Mapping a multiset to a set of pairs (p, j) is standard, and this is all the prime-power-divisor step does.
- The weighted sum ≤ 2 is just "each layer has at most C^k members" with D = 2(C+1) and a geometric series added on top.

Nothing beyond Erdős–Rado is gained. The Result is the conjecture written for integers with a Kraft-sum wrapper, so it is not worth keeping as a consequence.

**NOVELTY: KNOWN.** The per-layer statement (at most c^k integers with Ω = k and no r equal pairwise gcds) is the classical integer form of the sunflower problem. Erdős discussed it in 1964 and 1973 in connection with Erdős Problem #535. Erdős (1973) also records a stronger Ω-version from Abbott, which forbids equal gcds *with coprime quotients*. Abbott noted that the ordinary sunflower conjecture does not seem to be enough for that version. The submitted Result only forbids equal pairwise gcds. That is the weaker, easy case, where the plain conjecture is enough, so the Result does not touch Abbott's harder variant. I did not find this exact Kraft-sum form anywhere, but the packaging is trivial.

Sources:
- [formal-conjectures, ErdosProblems/535.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/535.lean): has the variants `sunflower_strong` and `sunflower_erdos_rado` and Abbott's remark
- [Erdős Problem a Day #535](https://erdosproblemaday.com/problem/535)
- [Erdős Problems, number theory tag](https://www.erdosproblems.com/tags/number%20theory)
- [arXiv 2512.20055](https://arxiv.org/pdf/2512.20055v1): sunflower equivalence for the LCM version, Problem #856
- [Wikipedia: Sunflower (mathematics)](https://en.wikipedia.org/wiki/Sunflower_(mathematics))
- [MathWorld: Sunflower Conjecture](https://mathworld.wolfram.com/SunflowerConjecture.html)
