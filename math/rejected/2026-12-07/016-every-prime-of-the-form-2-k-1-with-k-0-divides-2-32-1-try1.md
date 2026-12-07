# Every prime of the form 2^k + 1 with k > 0 divides 2^32 - 1

- Hypothesis: #16 F4 is the last Fermat prime ([file](../../hypotheses/016-f4-is-the-last-fermat-prime.md), [Lean](../../formal/H016.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [016-every-prime-of-the-form-2-k-1-with-k-0-divides-2-32-1-try1.lean](016-every-prime-of-the-form-2-k-1-with-k-0-divides-2-32-1-try1.lean)

## Result
Assuming the hypothesis, the following holds. Let k > 0. If 2^k + 1 is prime, then 2^k + 1 divides 2^32 - 1 = 4294967295.

So every odd prime that is one more than a power of two is a factor of the single number 2^32 - 1 = 3 · 5 · 17 · 257 · 65537. The result also implies the hypothesis, so the two statements are equivalent.

## How it follows from the hypothesis
1. Let p = 2^k + 1 be prime with k > 0. Mathlib's `pow_of_pow_add_prime` says that if a > 1, n ≠ 0 and a^n + 1 is prime, then n is a power of two. Applying it with a = 2 gives k = 2^m for some m, so p = 2^(2^m) + 1.
2. If m > 4, the hypothesis says 2^(2^m) + 1 is not prime. That contradicts step 1.
3. So m ≤ 4 and p is one of 3, 5, 17, 257 or 65537. A direct calculation shows that each of these divides 4294967295 = 2^32 - 1.
4. (Converse.) Suppose the result holds and 2^(2^n) + 1 is prime for some n > 4. Then 2^(2^n) + 1 divides 2^32 - 1. Since 2^n ≥ 32, we have 2^(2^n) + 1 > 2^32 - 1 > 0. A positive number cannot be divisible by a larger number, so this is a contradiction. The result therefore implies the hypothesis.

## Why the hypothesis is needed
The result is equivalent to the hypothesis, as step 4 shows. Proving it outright would mean showing that no Fermat number F_n with n ≥ 5 is prime, and that question is open. A prime F_5, F_6 or larger would be bigger than 2^32 - 1, so it could not divide it, and the statement would fail.

```lean
/-- Every prime of the form `2^k + 1` with `k > 0` divides `2^32 - 1 = 3 * 5 * 17 * 257 * 65537`. -/
def Result : Prop :=
  ∀ k : ℕ, 0 < k → Nat.Prime (2 ^ k + 1) → 2 ^ k + 1 ∣ 2 ^ 32 - 1
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **The English matches Result.** "Every prime of the form 2^k + 1 with k > 0 divides 2^32 − 1" is exactly what the Lean `Result` says. In ℕ, 2^32 − 1 = 4294967295 with no truncation problem. The writeup's own claim that Result and Hypothesis are equivalent is correct.

**Result is a restatement of the hypothesis, not a consequence of it.**
- Step 1 uses only known mathematics: if 2^k + 1 is prime then k is a power of 2 (Mathlib's `pow_of_pow_add_prime`). So "primes of the form 2^k + 1" are exactly the Fermat primes.
- Step 3 uses the known identity F0·F1·…·F(n−1) = Fn − 2. With n = 5 it gives 3·5·17·257·65537 = F5 − 2 = 2^32 − 1.
- With those two facts, "every such prime divides 2^32 − 1" just says "no Fermat prime is larger than F4", which is the hypothesis. Step 4 proves the converse directly.
- So the hypothesis is not driving any new mathematics. The statement has only been rewritten as a divisibility condition, and an equivalent restatement counts as a NO for FROM_WILD.

**It is already known.**
- PrimePages lists the curio that 2^32 − 1 is the product of the known Fermat primes and credits it to Capelle.
- OEIS A045544 (products of distinct Fermat primes) has 4294967295 as its largest term and notes this holds only "if there are no more Fermat primes". That is this conditional statement.
- The Wikipedia Fermat number page gives the product formula and the list of known Fermat primes.
- It is also the standard fact that F0⋯F4 = F5 − 2.

Nothing new here and nothing that depends on the hypothesis. Not worth keeping.

Sources:
- [PrimePages curio](https://t5k.org/curios/cpage/6390.html)
- [OEIS A045544](https://oeis.org/A045544)
- [Wikipedia – Fermat number](https://en.wikipedia.org/wiki/Fermat_number)
- [Bikenaga, Fermat Numbers](https://sites.millersville.edu/bikenaga/number-theory/fermat-numbers/fermat-numbers.html)
