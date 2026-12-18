# If F4 is the last Fermat prime, 65537 is the largest prime of the form 2^k + 1

- Hypothesis: #16 F4 is the last Fermat prime ([file](../../hypotheses/016-f4-is-the-last-fermat-prime.md), [Lean](../../formal/H016.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [016-if-f4-is-the-last-fermat-prime-65537-is-the-largest-prime-of-try1.lean](016-if-f4-is-the-last-fermat-prime-65537-is-the-largest-prime-of-try1.lean)

## Result
Suppose `2^k + 1` is prime for some natural number `k`. Then `2^k + 1` is one of 2, 3, 5, 17, 257 or 65537. Put differently, there are exactly six primes `p` for which `p - 1` is a power of two, and 65537 is the largest of them.

## How it follows from the hypothesis
1. If `k = 0`, then `2^k + 1 = 2`, which is in the list.
2. If `k ≠ 0` and `2^k + 1` is prime, then `k` is itself a power of two, say `k = 2^m`. Mathlib proves this as `pow_of_pow_add_prime`. The idea is that an odd factor `d > 1` of `k` would make `2^(k/d) + 1` a proper divisor of `2^k + 1`.
3. So `2^k + 1 = 2^(2^m) + 1` is a prime Fermat number. Taking `n = m` in the hypothesis shows that `m > 4` is impossible, so `m ≤ 4`.
4. Checking the cases `m = 0, 1, 2, 3, 4` gives the values 3, 5, 17, 257 and 65537.

## Why the hypothesis is needed
Without the hypothesis, step 3 fails. Proving the Result outright would mean showing that no Fermat number beyond F4 is prime, which is an open problem. The converse also holds, and it is proved below. If `n > 4` and `2^(2^n) + 1` were prime, it would be a prime of the form `2^k + 1` with `k = 2^n`. But it is at least `2^32 + 1`, which is larger than every number in the list. So the Result is equivalent to the hypothesis, and step 2 is what turns "the next Fermat number is composite" into a statement about every exponent `k`.

```lean
/-- Every prime of the form `2^k + 1` is one of 2, 3, 5, 17, 257, 65537. -/
def Result : Prop :=
  ∀ k : ℕ, Nat.Prime (2 ^ k + 1) →
    2 ^ k + 1 ∈ ({2, 3, 5, 17, 257, 65537} : Finset ℕ)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The headline ("65537 is the largest prime of the form 2^k + 1") and the first sentence of the Result section fit the Lean statement, which only says that every such prime belongs to the set {2, 3, 5, 17, 257, 65537}. The "put differently" line goes further. It says there are *exactly six* such primes. That adds an existence claim, that all six numbers really are primes of this form. The claim is true, but `Result` does not state it. The English therefore says more than the Lean, so the answer is NO under the strict reading. The gap is small and easy to fix: drop "exactly six" or add the existence part to the Lean.
- **From wild.** This is a restatement of the hypothesis. The only link between them is the classical fact that if 2^k + 1 is prime and k > 0, then k is a power of 2 (Mathlib's `pow_of_pow_add_prime`). That fact turns "every Fermat number after F4 is composite" into "every prime 2^k + 1 is F0 through F4 or 2", and the reverse direction is just a size bound. The write-up admits the two are equivalent. The hypothesis is not used to reach anything new. It is the same open conjecture with a standard textbook lemma applied and a finite check of m ≤ 4. The doubly exponential growth that makes the hypothesis surprising adds nothing to the Result.
- **Novelty.** This is standard material. Wikipedia's Fermat number page, the hypothesis's own source (https://en.wikipedia.org/wiki/Fermat_number), says that if 2^k + 1 is prime then k is a power of 2, so primes of this form are exactly the Fermat primes. The conditional "if no Fermat primes after F4, then 65537 is the largest prime of the form 2^k + 1" follows immediately and is folklore. I did not run a web search. The source page already covers the whole argument, so there was nothing new to look for.
- **Verdict:** not worth keeping. It is the conjecture rephrased through one standard lemma.
