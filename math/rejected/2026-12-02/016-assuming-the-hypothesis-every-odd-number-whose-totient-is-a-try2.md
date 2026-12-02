# Assuming the hypothesis, every odd number whose totient is a power of two divides 2^32 − 1

- Hypothesis: #16 F4 is the last Fermat prime ([file](../../hypotheses/016-f4-is-the-last-fermat-prime.md), [Lean](../../formal/H016.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [016-assuming-the-hypothesis-every-odd-number-whose-totient-is-a-try2.lean](016-assuming-the-hypothesis-every-odd-number-whose-totient-is-a-try2.lean)

## Result
Take any odd positive integer m. If Euler's totient φ(m) is a power of two, then m divides 2^32 − 1 = 4294967295 = 3 · 5 · 17 · 257 · 65537. So m can only be one of the 32 divisors of that number. In particular, no odd m has φ(m) = 2^k with k ≥ 32.

## How it follows from the hypothesis
1. Let p be a prime dividing m. Since p ∣ m, we get φ(p) ∣ φ(m), so p − 1 divides 2^k. Then p − 1 = 2^j for some j.
2. m is odd, so p ≠ 2. That gives j ≠ 0. Mathlib's `Nat.pow_of_pow_add_prime` says that if 2^j + 1 is prime, then j is a power of two, j = 2^t. So p = 2^(2^t) + 1.
3. The hypothesis rules out t > 4. So t ≤ 4 and p is one of 3, 5, 17, 257, 65537. Each of these divides 4294967295.
4. No prime appears twice in m. If p^2 ∣ m, then φ(p^2) = p(p − 1) divides φ(m) = 2^k. That forces p ∣ 2, so p = 2, which contradicts m being odd.
5. So every prime p has exponent at most 1 in m. If p divides m, its exponent in 4294967295 is at least 1 (step 3). Comparing exponents prime by prime gives m ∣ 2^32 − 1.

## Why the hypothesis is needed
The result is equivalent to the hypothesis, and the Lean file proves the converse too. Suppose some F_n with n > 4 were prime. Then m = F_n is odd and φ(F_n) = 2^(2^n). But F_n ≥ 2^32 + 1, so F_n cannot divide 2^32 − 1. So proving the Result without the hypothesis would settle an open problem.

```lean
/-- Every odd number whose Euler totient is a power of two divides `2^32 - 1`
(the product `3 * 5 * 17 * 257 * 65537`). -/
def Result : Prop :=
  ∀ m k : ℕ, Odd m → Nat.totient m = 2 ^ k → m ∣ 2 ^ 32 - 1
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: On MATCH: the English says the same thing as the Lean `Result`. Odd m with φ(m) = 2^k implies m ∣ 2^32 − 1. The case m = 0 is excluded because `Odd 0` is false. The extra remark that "no odd m has φ(m) = 2^k with k ≥ 32" is a correct consequence. The largest such odd m is 2^32 − 1 itself, with φ = 2^(1+2+4+8+16) = 2^31. That remark does not go beyond the formal statement.

On FROM_WILD: the Result is not a new consequence. It is the hypothesis restated through a classical fact: φ(m) is a power of 2 exactly when m is a power of 2 times a product of distinct Fermat primes (Gauss–Wantzel / Wantzel's totient computation). Once you know that fact, "every odd m with φ(m) = 2^k divides F0·F1·F2·F3·F4 = 2^32 − 1" just says "there are no Fermat primes beyond F4". The writeup itself says the two are equivalent and that the converse is proved. All the hypothesis does here is cut the known characterization down to the five known Fermat primes. That is the restatement case, so the answer is NO.

On NOVELTY: this is textbook material. OEIS A003401 and A058213 state the characterization of φ(x) = 2^k. They also say explicitly that if there are only 5 Fermat primes, the odd part of such x has only 32 possibilities. Those are exactly the 32 divisors of 2^32 − 1. Wikipedia's Constructible polygon article gives the same conditional finiteness. The hypothesis entry itself already tags it "[theorem: conditional result known]".

Search: "totient power of two iff product of power of 2 and distinct Fermat primes".

Verdict: not worth keeping. It is a known, equivalent reformulation of the hypothesis, not a new result that depends on it.

Sources:
- [OEIS A003401](https://oeis.org/A003401)
- [OEIS A058213](https://oeis.org/A058213)
- [Wikipedia: Constructible polygon](https://en.wikipedia.org/wiki/Constructible_polygon)
- [Wikipedia: Fermat number](https://en.wikipedia.org/wiki/Fermat_number)
