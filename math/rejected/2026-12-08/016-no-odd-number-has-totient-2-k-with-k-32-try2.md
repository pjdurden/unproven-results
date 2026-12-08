# No odd number has totient 2^k with k ≥ 32

- Hypothesis: #16 F4 is the last Fermat prime ([file](../../hypotheses/016-f4-is-the-last-fermat-prime.md), [Lean](../../formal/H016.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [016-no-odd-number-has-totient-2-k-with-k-32-try2.lean](016-no-odd-number-has-totient-2-k-with-k-32-try2.lean)

## Result
Let n be an odd natural number. If Euler's totient φ(n) is a power of two, 2^k, then k ≤ 31. So 2^32, 2^33, 2^34, ... are never the totient of an odd number. Even numbers do reach these values, for example φ(2^(k+1)) = 2^k, so the restriction applies only to odd n.

## How it follows from the hypothesis
1. (`fermat_cases`) Let p be an odd prime with p = 2^j + 1. Mathlib's `pow_of_pow_add_prime` gives j = 2^m. If m > 4, the Hypothesis says 2^(2^m) + 1 is not prime, which is a contradiction. So m ≤ 4, and p is one of 3, 5, 17, 257, 65537.
2. (`odd_dvd`) By strong induction: if n is odd and φ(n) = 2^k, then n divides N = 4294967295 = 3·5·17·257·65537. Take a prime p dividing n and write n = p·m. Then p is odd, and m is odd and smaller than n.
   - If p divides m, then φ(pm) = p·φ(m). So p divides 2^k, which forces p = 2, a contradiction.
   - Otherwise p and m are coprime, so φ(n) = (p−1)·φ(m) = 2^k. Then p − 1 = 2^j, and φ(m) is also a power of two. Step 1 puts p in the list, so p divides N. By induction, m divides N. Since p and m are coprime, pm divides N.
3. (`totient_N`) φ(N) = 2·4·16·256·65536 = 2^31.
4. (`main`) Since n divides N, φ(n) divides φ(N). So 2^k divides 2^31, and k ≤ 31.
5. (`reverse`) For the converse, suppose F_n = 2^(2^n) + 1 were prime for some n > 4. Then F_n is odd and φ(F_n) = 2^(2^n), with 2^n ≥ 32. This contradicts the Result. So the Result is equivalent to the Hypothesis.

## Why the hypothesis is needed
Every Fermat prime F_m is odd, and φ(F_m) = 2^(2^m). Without the hypothesis there could be a sixth Fermat prime F_m with m ≥ 5. Then 2^(2^m) ≥ 2^32 would be the totient of an odd number. The `reverse` theorem proves that the Result implies the Hypothesis. So the Result cannot be proved without first settling the open problem.

```lean
/-- No odd number has totient `2^k` with `k ≥ 32`. -/
def Result : Prop :=
  ∀ n k : ℕ, Odd n → Nat.totient n = 2 ^ k → k ≤ 31
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement says exactly what `Result` says. For odd n, φ(n) = 2^k implies k ≤ 31, which is the same as saying no odd n has φ(n) = 2^k with k ≥ 32. The note that even n are excluded is accurate, since φ(2^(k+1)) = 2^k. Nothing is overstated.
- **From the wild part: no, because it's a restatement.** The `reverse` theorem shows that Result ⇔ Hypothesis, so this proof adds nothing to the hypothesis. The only work in it is a classical fact: for odd n, φ(n) is a power of 2 exactly when n is a product of distinct Fermat primes (Gauss–Wantzel). From that fact the Result is just "F4 is the last Fermat prime", reworded as "φ(3·5·17·257·65537) = 2^31 is the largest power-of-two totient of an odd number." The equivalence is standard. The hypothesis card itself lists the constructible-polygon version as a known conditional result, and the Result is that same statement with "constructible odd polygons" replaced by "odd n with power-of-two totient". So the hypothesis is used, but the Result is the hypothesis in different words, not a consequence of it.
- **Novelty: known.** Wikipedia's constructible polygon page says Wantzel's result comes down to φ(n) being a power of 2 exactly in the Gauss cases. OEIS A058213 states that φ(x) is a power of 2 if and only if x is a power of 2 times distinct Fermat primes. OEIS A003401 and A053576 say that beyond the 31 known odd cases, no other power of 2 is known to be the totient of an odd number. That is this Result, already stated conditionally on there being no more Fermat primes.
- **Verdict:** Don't keep it. It's a correct Lean formalization of a textbook equivalence, not a new consequence.

Sources:
- [Constructible polygon (Wikipedia)](https://en.wikipedia.org/wiki/Constructible_polygon)
- [OEIS A058213](https://oeis.org/A058213)
- [OEIS A003401](https://oeis.org/A003401)
- [OEIS A053576](https://oeis.org/A053576)
- [Fermat number (Wikipedia)](https://Www.Wikipedia.org/wiki/Fermat_prime)
- [OEIS wiki: Fermat primes](https://oeis.org/wiki/Fermat_primes)
