# Hypothesis H implies there are infinitely many primes p for which 2^p - 1 is composite

- Hypothesis: #7 Schinzel's hypothesis H ([file](../../hypotheses/007-schinzel-s-hypothesis-h.md), [Lean](../../formal/H007.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [007-hypothesis-h-implies-there-are-infinitely-many-primes-p-for-try1.lean](007-hypothesis-h-implies-there-are-infinitely-many-primes-p-for-try1.lean)

## Result
There are infinitely many prime numbers p for which the Mersenne number 2^p - 1 is not prime.

## How it follows from the hypothesis
1. **The two polynomials meet the conditions.** Take f₁ = 4X + 3 and f₂ = 8X + 7 in ℤ[X].
   - Each is a degree 1 polynomial aX + b with a - b = 1, so it is irreducible. Suppose aX + b = g·h. The degrees add to 1, so one factor is a constant c. Then c divides both coefficients a and b, so c divides a - b = 1 and c is a unit (lemma `lin_irr`).
   - Their leading coefficients 4 and 8 are positive (`lin_lc`).
2. **There is no fixed prime divisor.** At n = -1 the product is (-1)(-1) = 1, and no prime divides 1.
3. **Apply the hypothesis.** It gives infinitely many n with p = 4n + 3 and q = 8n + 7 = 2p + 1 both prime. Removing n = 0 still leaves infinitely many such n. Each remaining n satisfies n ≥ 1, so p ≥ 7.
4. **q divides 2^p - 1** (`sg_dvd`). Since q ≡ 7 (mod 8), 2 is a square modulo q (Mathlib's `ZMod.exists_sq_eq_two_iff`, the supplementary law for 2). Euler's criterion (`ZMod.euler_criterion`) then gives 2^(q/2) = 2^p ≡ 1 (mod q).
5. **q is a proper divisor.** For p ≥ 4 we have 2p + 2 < 2^p (`two_pow_gt`), so 1 < q < 2^p - 1. Because 2^p - 1 has a divisor strictly between 1 and itself, it is not prime.
6. **Infinitely many such p.** The map n ↦ 4n + 3 is injective. So the infinite set of n from step 3 gives infinitely many distinct primes p with 2^p - 1 composite (`inf_of_map`).

## Why the hypothesis is needed
Nobody knows whether infinitely many Mersenne numbers with prime exponent are composite. The classical proofs only show that particular ones, such as 2^11 - 1, are composite. The argument above needs infinitely many Sophie Germain pairs (p, 2p + 1) with p ≡ 3 (mod 4). Whether such pairs go on forever is an open question, and here the hypothesis supplies them.

```lean
/-- There are infinitely many primes `p` whose Mersenne number `2 ^ p - 1` is not prime. -/
def Result : Prop :=
  Set.Infinite {p : ℕ | p.Prime ∧ ¬ (2 ^ p - 1).Prime}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:
- **Match:** The English claim ("infinitely many primes p with 2^p − 1 not prime") says exactly what `Result` says, no more and no less.
- **From the wild part:** `Result` is an open problem. Nobody knows unconditionally that infinitely many Mersenne numbers with prime exponent are composite, so known mathematics doesn't give it for free. The argument really needs infinitely many Sophie Germain pairs (p, 2p+1) with p ≡ 3 (mod 4), and that is the open, wild content of Hypothesis H. The no-fixed-prime-divisor check at n = −1 is a real check. The hypothesis is used as a two-linear-form case of Dickson's conjecture, which is much weaker than full H. Still, the result is not a restatement or special case of H, because steps 4–5 (2p+1 divides 2^p − 1 by the supplementary law for 2 plus Euler's criterion) are honest extra number theory.
- **Novelty:** This is a well-known classical remark. Wikipedia's Mersenne prime article says it is unknown whether infinitely many prime-exponent Mersenne numbers are composite, and that this "would follow from" infinitely many Sophie Germain primes ≡ 3 (mod 4). The step "2p+1 divides M_p" goes back to Euler and Lagrange (examples: 23 | M11, 47 | M23, 167 | M83). Deriving it from H is just routing that same known implication through a stronger hypothesis.
- **Verdict:** The formalisation is correct and uses H for real, but the mathematics is textbook. It's only worth keeping as a sanity-check example, not as a new result.
- **Search:** "Mersenne numbers prime exponent infinitely many composite Sophie Germain primes congruent to 3 mod 4"
- **Sources:**
  - [Mersenne prime – Wikipedia](https://en.wikipedia.org/wiki/Mersenne_prime)
  - [Safe and Sophie Germain primes – Wikipedia](https://en.wikipedia.org/wiki/Safe_and_Sophie_Germain_primes)
  - ["Infinitely many composites", Math. Gazette (Cambridge)](https://resolve.cambridge.org/core/services/aop-cambridge-core/content/view/A522BC5767166463A1B00FECE6B68BD4/S0025557224000044a.pdf/infinitely_many_composites.pdf)
