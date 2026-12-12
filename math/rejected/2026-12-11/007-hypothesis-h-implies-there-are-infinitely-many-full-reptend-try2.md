# Hypothesis H implies there are infinitely many full reptend primes (primes p where 1/p has decimal period p − 1)

- Hypothesis: #7 Schinzel's hypothesis H ([file](../../hypotheses/007-schinzel-s-hypothesis-h.md), [Lean](../../formal/H007.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [007-hypothesis-h-implies-there-are-infinitely-many-full-reptend-try2.lean](007-hypothesis-h-implies-there-are-infinitely-many-full-reptend-try2.lean)

## Result
There are infinitely many primes p for which 10 is a primitive root modulo p. Equivalently, for infinitely many primes p the decimal expansion of 1/p repeats with the longest possible period, p − 1. Examples are 7, 17, 19, 23, 29 and 47. That infinitely many such primes exist is the base-10 case of Artin's primitive root conjecture.

## How it follows from the hypothesis
1. Take the two linear polynomials q(X) = 20X + 3 and P(X) = 40X + 7. Each is primitive (−1·20 + 7·3 = 1 and 3·40 − 17·7 = 1). Over ℤ, primitive and degree 1 means irreducible: by Gauss's lemma it is enough to check irreducibility over ℚ, and every degree-1 polynomial over ℚ is irreducible. Both leading coefficients are positive.
2. The product has no fixed prime divisor. At n = 0 the product is 21 and at n = 1 it is 23 · 47 = 1081. Since 103 · 21 − 2 · 1081 = 1, no prime divides both values.
3. Hypothesis H therefore gives infinitely many n for which q = 20n + 3 and P = 40n + 7 = 2q + 1 are both prime. The map n ↦ 40n + 7 is injective, so this gives infinitely many such primes P.
4. Fix one such P. Then P ≡ 7 (mod 8), so 2 is a square mod P. Also P ≡ 2 (mod 5), and 2 is not a square mod 5, so by quadratic reciprocity (5 ≡ 1 mod 4) 5 is not a square mod P.
5. By Euler's criterion, 2^q = 1 and 5^q = −1 in ZMod P, since q = P/2. So 10^q = −1, and hence 10^(2q) = 1.
6. The order d of 10 divides 2q and does not divide q, because 10^q = −1 ≠ 1 when P > 2. If d divided 2, then 10² = 1, and since q is odd, 10 = 10^q = −1. That would mean P divides 11, which is impossible because P ≡ 7 (mod 8). Since q is prime, the only divisor of 2q left is d = 2q = P − 1.

## Why the hypothesis is needed
No one knows how to prove that 10, or any other specific non-square integer, is a primitive root for infinitely many primes. That is Artin's conjecture, which is still open. Hooley proved it assuming the generalized Riemann hypothesis, and unconditional results only show that some number in a small finite set works, never 10 in particular. The argument above uses H in an essential way: it needs infinitely many simultaneous prime pairs (q, 2q + 1) inside a fixed residue class mod 40, so that Euler's criterion and reciprocity force 10 to have the maximal order.

```lean
/-- `p` is a full reptend prime: `p` is prime and `10` has multiplicative order `p - 1`
modulo `p`, i.e. the decimal expansion of `1/p` has the maximal period `p - 1`. -/
def FullReptend (p : ℕ) : Prop := p.Prime ∧ orderOf (10 : ZMod p) = p - 1

/-- There are infinitely many full reptend primes. -/
def Result : Prop := Set.Infinite {p : ℕ | FullReptend p}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:
- **MATCH:** `Result` says the set {p : p prime and orderOf (10 : ZMod p) = p − 1} is infinite. That is exactly "infinitely many full reptend primes", which is the same as saying 10 is a primitive root mod p for infinitely many p. The small cases cause no trouble. For p = 2 and p = 5, 10 is 0 in ZMod p, so its order is 0 and neither prime counts. For p = 3, 10 is 1, so its order is 1, not 2, and 3 doesn't count either. The English claim adds nothing that `Result` lacks.
- **FROM_WILD:** `Result` is the base-10 case of Artin's primitive root conjecture. It is open unconditionally and has only been proved under GRH (Hooley). Heath-Brown's unconditional results cover "one of three numbers", never 10 in particular. Known mathematics alone doesn't give it, and it isn't a restatement of H. The proof does use the wild part of H: infinitely many n at which 20n+3 and 40n+7 are prime at the same time. That is a two-linear-form case of H, the Dickson/Sophie Germain pattern, and it is still open. Everything after that step is elementary (Euler's criterion, quadratic reciprocity). The use is narrow, since only the linear Dickson case is needed and not full H. It is still substantive, because the unproved simultaneous-primality claim does all the heavy lifting.
- **NOVELTY:** This is classical folklore. Suppose p is a Sophie Germain prime in a suitable residue class and q = 2p+1 is the matching safe prime. Then q is a full reptend prime in base 10, because for a safe prime every quadratic non-residue other than −1 is a primitive root. Wikipedia's safe-prime article states almost exactly this: "the decimal expansion of 1/q will produce a stream of q − 1 pseudo-random digits, if q is the safe prime of a Sophie Germain prime p, with p congruent to 3, 9, or 11 modulo 20." The case p ≡ 3 (mod 20) is exactly the class used here, since 20n+3 gives q = 40n+7. So "infinitely many Sophie Germain primes in the right class mod 20 ⇒ Artin for base 10" is already known. Getting those primes from Schinzel H (or Dickson) is the standard step. Nothing here is new; the contribution is the Lean formalization.
- **Verdict:** The match is correct and the conditional dependence is real. The mathematics is a well-known observation and only needs the linear (Dickson) case of H. It's worth keeping only as a formalization exercise, not as a new result.
- **Searches:** I ran one query: "full reptend prime safe prime Sophie Germain 10 primitive root p ≡ 7 mod 40". Sources:
  - [Safe and Sophie Germain primes (Wikipedia)](https://en.wikipedia.org/wiki/Safe_and_Sophie_Germain_primes)
  - [Safe prime (Wikipedia)](https://www.Wikipedia.org/wiki/Safe_prime)
  - [Full reptend prime (Wikipedia)](https://en.wikipedia.org/wiki/Full_reptend_prime)
  - [Full reptend primes (OEIS wiki)](https://oeis.org/wiki/Full_reptend_primes)
  - [Sophie Germain prime (subwiki)](https://number.subwiki.org/wiki/Sophie_Germain_prime)
