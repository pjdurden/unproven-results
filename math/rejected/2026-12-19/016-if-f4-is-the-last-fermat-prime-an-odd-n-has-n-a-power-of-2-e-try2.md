# If F4 is the last Fermat prime, an odd n has φ(n) a power of 2 exactly when n divides 2^32 − 1

- Hypothesis: #16 F4 is the last Fermat prime ([file](../../hypotheses/016-f4-is-the-last-fermat-prime.md), [Lean](../../formal/H016.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [016-if-f4-is-the-last-fermat-prime-an-odd-n-has-n-a-power-of-2-e-try2.lean](016-if-f4-is-the-last-fermat-prime-an-odd-n-has-n-a-power-of-2-e-try2.lean)

## Result

Let n be an odd natural number. Then Euler's totient φ(n) is a power of 2 if and only if n divides 2^32 − 1 = 4294967295.

Put another way, the odd n whose unit group (ℤ/nℤ)^× has order a power of two are exactly the divisors of the single number 4294967295. The "if" direction needs no assumption. The hypothesis is used only for the "only if" direction.

## How it follows from the hypothesis

1. **The factors of 2^32 − 1.** 2^32 − 1 = 3 · 5 · 17 · 257 · 65537, and these five factors are pairwise coprime primes. φ is multiplicative, so φ(2^32 − 1) = 2 · 4 · 16 · 256 · 65536 = 2^31.
2. **"If" direction, with no hypothesis.** If n ∣ 2^32 − 1, then φ(n) ∣ φ(2^32 − 1) = 2^31. Since 2 is prime, φ(n) is a power of 2.
3. **n is squarefree.** Suppose n is odd and φ(n) = 2^k, and let p be a prime with p^2 ∣ n. Then φ(p^2) = p·(p − 1) divides 2^k, so p ∣ 2^k and therefore p = 2. That gives 2 ∣ n, which contradicts n being odd.
4. **Each prime factor is a Fermat prime.** Let p be a prime dividing n. Then p − 1 = φ(p) divides 2^k, so p − 1 = 2^j. Here j ≠ 0 because p is odd. Since 2^j + 1 is prime, Mathlib's `Nat.pow_of_pow_add_prime` gives j = 2^m.
5. **Apply the hypothesis.** p = 2^(2^m) + 1 is prime, so the hypothesis forces m ≤ 4. Therefore p ∈ {3, 5, 17, 257, 65537}.
6. **Put it together.** A squarefree n is the product of its prime factors. By steps 4 and 5 these factors form a subset of {3, 5, 17, 257, 65537}, so n divides their full product, which is 2^32 − 1.
7. **Converse (`reverse`).** Suppose the Result holds and F = 2^(2^n) + 1 is prime for some n > 4. F is odd and φ(F) = 2^(2^n), so F ∣ 2^32 − 1. But 2^n ≥ 32 makes F > 2^32 − 1, which is a contradiction.

## Why the hypothesis is needed

Without the hypothesis, only the "if" direction (steps 1 and 2) holds. Suppose some F_m with m > 4 were prime. Then n = F_m is odd and φ(n) = 2^(2^m) is a power of 2. But n is larger than 2^32 − 1, so it cannot divide it, and the Result would fail. The `reverse` theorem proves this formally, so the Result is equivalent to the hypothesis. What the Result adds is the route through φ: it covers every odd modulus n, not only numbers of the form 2^k + 1, and it describes all such n as the divisors of one explicit number.

```lean
/-- For odd `n`, Euler's totient `φ(n)` is a power of two exactly when
`n` divides `2^32 - 1 = 3 * 5 * 17 * 257 * 65537`. -/
def Result : Prop :=
  ∀ n : ℕ, Odd n → ((∃ k : ℕ, Nat.totient n = 2 ^ k) ↔ n ∣ 2 ^ 32 - 1)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: The English text matches the Lean Result: for every odd n, φ(n) is a power of 2 exactly when n divides 2^32 − 1. The extra claim that the Result is equivalent to the hypothesis also checks out, since the `reverse` argument holds.

FROM_WILD is NO because the Result is a known equivalent restatement of the hypothesis, which is one of the NO cases. It is known that φ(n) is a power of 2 exactly when n is a power of 2 times a product of distinct Fermat primes; this is the Gauss–Wantzel condition. So "every odd n with φ(n) a power of 2 divides 3·5·17·257·65537" just says "there are no Fermat primes beyond F4" in other words. The proof shows the two are equivalent, which confirms that nothing is gained beyond the hypothesis itself. The hypothesis does real work only in the "only if" direction, and there it is the whole content. The "if" direction is elementary.

NOVELTY is KNOWN because this is a classical, well-documented fact. OEIS A045544 lists the odd n for which a regular n-gon is constructible, or equivalently φ(n) is a power of 2. That list is exactly the 31 divisors of 4294967295 greater than 1 (the Result also counts n = 1). OEIS and Wikipedia both say directly that if there are no more Fermat primes, then 4294967295 is the last term. The hypothesis entry's own "If true" line already says this ("[conditional result known]").

Not worth keeping.

Search: "odd n totient power of 2 divisors of 2^32-1 Fermat primes constructible polygon 4294967295".

Sources:
- [OEIS A045544](https://oeis.org/A045544)
- [Wikipedia: 4,294,967,295](https://en.wikipedia.org/wiki/4,294,967,295)
- [OEIS wiki: Constructible polygons](https://oeis.org/wiki/Constructible_polygons)
- [OEIS wiki: Fermat primes](https://oeis.org/wiki/Fermat_primes)
- [Wikipedia: Constructible polygon](https://www.Wikipedia.com/wiki/Constructible_polygon)
- [Prime Curios: 4294967295](https://t5k.org/curios/page.php/4294967295.html)
