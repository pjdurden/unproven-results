# If F4 is the last Fermat prime, then φ(n) = 2^k forces 2^(k-31) to divide n

- Hypothesis: #16 F4 is the last Fermat prime ([file](../../hypotheses/016-f4-is-the-last-fermat-prime.md), [Lean](../../formal/H016.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [016-if-f4-is-the-last-fermat-prime-then-n-2-k-forces-2-k-31-to-d-try2.lean](016-if-f4-is-the-last-fermat-prime-then-n-2-k-forces-2-k-31-to-d-try2.lean)

## Result
Let φ be Euler's totient. If φ(n) = 2^k, then 2^(k-31) divides n. The subtraction is truncated, so for k ≤ 31 the statement says nothing.

In words: when the totient of n is a large power of two, n is almost entirely a power of two. The odd part of n can reduce φ(n) by a factor of at most 2^31.

## How it follows from the hypothesis
1. **Only five odd primes have p - 1 a power of two.** Let p be an odd prime with p - 1 dividing 2^k. Then p - 1 = 2^m with m ≠ 0. Mathlib's `Nat.pow_of_pow_add_prime` gives m = 2^t for some t. Since 2^(2^t) + 1 is prime, the hypothesis forces t ≤ 4. So p is one of 3, 5, 17, 257, 65537 (`fermat_mem`).
2. **No odd prime appears squared.** Suppose p is an odd prime, φ(d) divides 2^k and p² divides d. Then φ(p²) = p(p - 1) divides φ(d), which divides 2^k. So p divides 2, which is impossible (`not_sq_dvd`).
3. **The odd part divides 2^32 - 1.** Let d be odd with φ(d) dividing 2^k. By step 2, d is squarefree, so d equals the product of its prime factors. By step 1, each of those primes lies in {3, 5, 17, 257, 65537}. So d divides 3·5·17·257·65537 = 4294967295 = 2^32 - 1 (`odd_dvd`).
4. **φ(2^32 - 1) = 2^31.** The five factors are distinct primes, so φ is multiplicative over them: φ = 2·4·16·256·65536 = 2^31 (`totient_big`). By step 3, φ(d) divides 2^31, so φ(d) ≤ 2^31.
5. **The bound.** Write n = 2^a·d with d odd. Then 2^k = φ(2^a)·φ(d) ≤ 2^a·2^31. So k ≤ a + 31, and 2^(k-31) divides 2^a, which divides n (`main`).

The converse also holds (`reverse`). Suppose F_m = 2^(2^m) + 1 were prime for some m > 4. Then φ(F_m) = 2^(2^m), and 2^m ≥ 32. The Result would then make 2 divide F_m, but F_m is odd. So the Result is equivalent to the hypothesis.

## Why the hypothesis is needed
Without the hypothesis, a Fermat prime F_m with m > 4 would be an odd number whose totient is 2^(2^m), with 2^m ≥ 32. That number would break the Result. Proving the Result outright would therefore settle whether F4 is the last Fermat prime, which is an open problem. Steps 2 to 5 hold unconditionally. The only open input is that every Fermat prime is one of F0 to F4.

```lean
/-- If `φ n = 2^k`, then `2^(k-31)` divides `n` (truncated subtraction). -/
def Result : Prop :=
  ∀ n k : ℕ, Nat.totient n = 2 ^ k → 2 ^ (k - 31) ∣ n
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **MATCH.** The English claim says the same thing as `Result`, including the truncated subtraction (for k ≤ 31 the statement is empty). It claims no more than that.

**FROM_WILD.** The truth of the Result does depend on the hypothesis, but only because the Result is the hypothesis in another form, so I answer NO.
- The write-up proves the converse itself (`reverse`). A Fermat prime F_m with m > 4 is odd and has φ(F_m) = 2^(2^m) with 2^m ≥ 32, so it breaks the Result directly. The Result and the Hypothesis are therefore logically equivalent.
- Everything except the hypothesis is the classical Gauss–Wantzel/Gauss totient fact: φ(n) is a power of 2 exactly when n = 2^a · (a product of distinct Fermat primes).
- If you add "the only Fermat primes are F0 to F4", the odd part of n divides 3·5·17·257·65537 = 2^32 − 1. Then φ(odd part) ≤ 2^31, and the bound follows at once.
- So the Result is just "F4 is the last Fermat prime" restated as a bound on n. It is the same as the hypothesis's own "If true" line: the odd constructible n form a finite list.
- The hypothesis is not used in a trivial way, but the Result is still a restatement or direct corollary of a known characterization. It adds no new mathematics, so it fails the "restatement" test.

**NOVELTY.** The key characterization is classical.
- OEIS A058213 and A003401 state that φ(x) is a power of 2 if and only if x is a power of 2 times a product of distinct Fermat primes.
- Wikipedia's article on constructible polygons ties this to Gauss–Wantzel and says the list is complete only if no further Fermat primes exist.
- The exact constant 2^31 = φ(2^32 − 1) follows immediately from that. I didn't find this particular "2^(k−31) divides n" form stated anywhere, but it is a trivial repackaging of known facts.

**Verdict:** not worth keeping. It is an equivalent restatement of the open hypothesis combined with the textbook Gauss–Wantzel characterization.

Searches: "totient is a power of 2 iff n is power of 2 times product of distinct Fermat primes"

Sources:
- [OEIS A058213](https://oeis.org/A058213)
- [OEIS A003401](https://oeis.org/A003401)
- [Constructible polygon – Wikipedia](https://en.wikipedia.org/wiki/Constructible_polygon)
- [Fermat number – Wikipedia](https://Www.Wikipedia.org/wiki/Fermat_prime)
- [Physics Forums: φ(n) a power of 2](https://www.physicsforums.com/threads/proof-about-itex-phi-n-itex-being-a-power-of-2.691973/)
