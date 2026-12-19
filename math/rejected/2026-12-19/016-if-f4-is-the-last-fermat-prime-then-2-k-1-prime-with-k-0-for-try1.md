# If F4 is the last Fermat prime, then 2^k + 1 prime with k > 0 forces k ∣ 16

- Hypothesis: #16 F4 is the last Fermat prime ([file](../../hypotheses/016-f4-is-the-last-fermat-prime.md), [Lean](../../formal/H016.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [016-if-f4-is-the-last-fermat-prime-then-2-k-1-prime-with-k-0-for-try1.lean](016-if-f4-is-the-last-fermat-prime-then-2-k-1-prime-with-k-0-for-try1.lean)

## Result
Suppose k is a positive integer and 2^k + 1 is prime. Then k divides 16, so k is one of 1, 2, 4, 8 or 16. It follows that there are at most six primes of the form 2^k + 1 (counting 2 = 2^0 + 1), and every prime p with p - 1 a power of two is at most 65537.

## How it follows from the hypothesis
1. Let 0 < k and suppose 2^k + 1 is prime. Mathlib's `pow_of_pow_add_prime` (with a = 2, so 1 < a holds) says that if a^k + 1 is prime and k ≠ 0, then k is a power of two. So k = 2^m for some m.
2. This makes 2^k + 1 the Fermat number 2^(2^m) + 1, and it is prime. If m > 4, the hypothesis says this number is not prime, which is a contradiction. So m ≤ 4.
3. Because m ≤ 4, 2^m divides 2^4 = 16. So k ∣ 16.
4. (Converse) Assume the Result and let n > 4. If 2^(2^n) + 1 were prime, then taking k = 2^n > 0 in the Result gives 2^n ∣ 16, so 2^n ≤ 16. But 2^n ≥ 2^5 = 32, which is a contradiction. So the Result is equivalent to the hypothesis.

## Why the hypothesis is needed
Without the hypothesis, step 2 has nothing to work with. Whether some Fermat number past F4 is prime is an open problem. If any F_m with m > 4 were prime, then k = 2^m > 16 would be a counterexample to the Result. The `reverse` theorem below shows the Result implies the hypothesis, so the two are equivalent and the Result cannot be proved unconditionally with current knowledge. Its content is the classical reduction that a prime 2^k + 1 needs k to be a power of two, combined with the open claim.

```lean
/-- Any prime of the form `2^k + 1` with `k > 0` has `k ∣ 16`,
i.e. `k ∈ {1, 2, 4, 8, 16}`. -/
def Result : Prop :=
  ∀ k : ℕ, 0 < k → Nat.Prime (2 ^ k + 1) → k ∣ 16
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH fails.** The Lean Result says only this: if k > 0 and 2^k + 1 is prime, then k ∣ 16. The English "Result" section claims more than that. It adds that there are at most six primes of the form 2^k + 1 (counting 2 = 2^0 + 1), and that every prime p with p − 1 a power of two is at most 65537. Both follow easily, but the Lean statement does not say either one. Since the English claims more than the Result, the answer is NO.
- **FROM_WILD fails.** The Result is the hypothesis restated. The proposer's own `reverse` direction shows the two are equivalent. The only link between them is the classical fact (already in Mathlib as `pow_of_pow_add_prime`) that 2^k + 1 prime forces k to be a power of two. That turns "F_n is composite for n > 4" into "k ∣ 16" with no new content. The open hypothesis carries all of the weight, and the Result just writes it in a different notation. Nothing new depends on the wild part beyond the hypothesis itself.
- **NOVELTY: known.** Wikipedia's Fermat number page and other standard sources already state that 2^k + 1 prime implies k is a power of two, so every such prime is a Fermat prime. They also say that whether F0–F4 are the only Fermat primes is open. That makes "F4 is the last Fermat prime" the same textbook statement as "2^k + 1 prime ⇒ k ∈ {1, 2, 4, 8, 16}". Search: "2^k+1 prime implies k power of two Fermat prime equivalent finitely many Fermat primes".
- **Verdict:** not worth keeping. It is a reformulation that is equivalent to the hypothesis, and the English oversells what was proved.

Sources:
- [Fermat number (Wikipedia)](https://en.wikipedia.org/wiki/Fermat_number)
- [Fermat prime (AoPS wiki)](https://artofproblemsolving.com/wiki/index.php?title=Fermat_prime)
- [Primes with two non-zero bits (John D. Cook)](https://www.johndcook.com/blog/2023/01/12/two-bit-primes/)
