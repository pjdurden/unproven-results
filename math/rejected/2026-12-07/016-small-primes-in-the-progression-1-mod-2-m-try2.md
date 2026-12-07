# Small primes in the progression 1 mod 2^m

- Hypothesis: #16 F4 is the last Fermat prime ([file](../../hypotheses/016-f4-is-the-last-fermat-prime.md), [Lean](../../formal/H016.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [016-small-primes-in-the-progression-1-mod-2-m-try2.lean](016-small-primes-in-the-progression-1-mod-2-m-try2.lean)

## Result
For every m ≥ 6 there is a prime p with p ≡ 1 (mod 2^m) and p < 2^(2^(m-2)).

Put q = 2^m. The result says the progression 1, 1+q, 1+2q, ... contains a prime below 2^(q/4). Without the hypothesis, the elementary method takes a prime factor of the Fermat number F_{m-1} = 2^(q/2) + 1, and the only bound on that factor is 2^(q/2) + 1. The hypothesis halves the exponent, from q/2 to q/4.

## How it follows from the hypothesis
1. Write m = k + 2 with k ≥ 4, and let N = 2^(2^(k+1)) + 1 = F_{k+1}. Since k + 1 > 4, the hypothesis says N is not prime. Also N ≠ 1.
2. Let p be the smallest prime factor of N. Because N is composite, p^2 ≤ N (`Nat.minFac_sq_le_self`).
3. Lemma: if a prime p divides 2^(2^n) + 1, then 2^(n+1) divides p − 1.
   - N is odd, so p ≠ 2. In ZMod p we have 2^(2^n) = −1, and −1 ≠ 1.
   - Squaring gives 2^(2^(n+1)) = 1. So the order of 2 is exactly 2^(n+1) (`orderOf_eq_prime_pow`).
   - Fermat's little theorem gives 2^(p−1) = 1. So 2^(n+1) divides p − 1.
4. Apply the lemma with n = k + 1. This gives 2^(k+2) | p − 1, which means p ≡ 1 (mod 2^m).
5. Let A = 2^(2^k). Then N = A^2 + 1, A ≥ 4, and A is even. Suppose p ≥ A.
   - If p = A, then p is an even prime, so p = 2. That contradicts A ≥ 4.
   - If p > A, then p^2 ≥ (A+1)^2 > A^2 + 1 = N. That contradicts step 2.
   So p < A = 2^(2^(m-2)).

## Why the hypothesis is needed
Without the hypothesis, the cyclotomic method only gives a prime ≡ 1 (mod 2^m) that divides F_{m-1}, and that prime is bounded only by about 2^(2^(m-1)). Dirichlet's theorem, which is in Mathlib, says such primes exist but gives no bound on their size. Proving the bound 2^(2^(m-2)) for every m ≥ 6 in another way would need explicit, effective estimates for primes in progressions modulo powers of 2. Mathlib has none of these.

The hypothesis does the work directly. Every F_n with n > 4 is composite, so it has a prime factor no larger than its square root, and step 3 shows that this factor automatically lies in the progression. The result is strictly weaker than the hypothesis, because it does not say the prime divides F_{m-1}.

```lean
/-- For every `m ≥ 6` there is a prime `p ≡ 1 (mod 2^m)` with `p < 2^(2^(m-2))`. -/
def Result : Prop :=
  ∀ m : ℕ, 6 ≤ m → ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD 2 ^ m] ∧ p < 2 ^ (2 ^ (m - 2))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English text says the same thing as the Lean `Result`: for every m ≥ 6 there is a prime p ≡ 1 (mod 2^m) with p < 2^(2^(m-2)). The proof sketch works with F_{m-1} = F_{k+1}, which is consistent. Nothing extra is claimed.

- **FROM_WILD.** The Result is a very weak bound and is already true without the hypothesis.
  - The bound is doubly exponential in m. With q = 2^m it reads p_min(1 mod q) < 2^(q/4), which is exponential in the modulus.
  - Linnik's theorem with effective constants gives p_min(a mod q) ≤ C·q^L. Xylouris gives L ≈ 5.18 with an effectively computable C (the search summary says "5.18"; L = 5 is the usual citation). Heath-Brown has L = 5.5. Even a crude version of this is polynomial in q, so it beats 2^(q/4) for all large m.
  - The finitely many small m can be settled by computing directly. For m = 6, the prime 193 ≡ 1 (mod 64) is far below 2^16. A crude Brun–Titchmarsh/Siegel–Walfisz-type argument with explicit constants would also do.
  - So the Result follows from known mathematics plus a finite check. The submission itself says the hypothesis only "halves the exponent" of a trivial bound. The hypothesis is used in a narrow, specific way: a composite F_{m-1} has its smallest factor below its square root. Its real strength, that F_n is composite for every n > 4, does nothing beyond that local bound.
  - The "why the hypothesis is needed" section only shows that Mathlib lacks effective Linnik. That is a gap in the formal library, not a reason the mathematics needs the hypothesis.

- **NOVELTY.** One web search, on explicit and effective Linnik bounds. The ingredients are classical: prime factors of F_n are ≡ 1 (mod 2^(n+1)) (Euler/Lucas), and Linnik's theorem with effective constants is standard. I did not find this exact weak statement published, but it is immediately implied by known results, so I count it as KNOWN.
  - [arXiv 1802.00085, Bennett–Martin–O'Bryant–Rechnitzer](https://arxiv.org/abs/1802.00085v1): explicit bounds for primes in progressions. The summary only confirms nth-prime bounds for q ≤ 4500, not an all-moduli least-prime bound. That isn't needed here.
  - [Illinois J. Math version](https://projecteuclid.org/euclid.ijm/1552442669)
  - [Linnik's constant, Tao's optimization-problems page](https://teorth.github.io/optimizationproblems/constants/65a.html): L = 5 (Xylouris), with effective constants.
  - [arXiv 2003.01925](https://arxiv.org/pdf/2003.01925): under GRH, P(a,q) ≤ (φ(q) log q)^2.
  - [Fermat number, Wikipedia](https://en.wikipedia.org/wiki/Fermat_number)

- **Verdict: not worth keeping.** The Result is a trivially weak consequence of known, effectively bounded results on primes in arithmetic progressions.
