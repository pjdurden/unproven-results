# If F4 is the last Fermat prime, no base a gives a^((F_n−1)/2) ≡ −1 (mod F_n) for any n ≥ 5

- Hypothesis: #16 F4 is the last Fermat prime ([file](../../hypotheses/016-f4-is-the-last-fermat-prime.md), [Lean](../../formal/H016.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [016-if-f4-is-the-last-fermat-prime-no-base-a-gives-a-f-n-1-2-1-m-try2.lean](016-if-f4-is-the-last-fermat-prime-no-base-a-gives-a-f-n-1-2-1-m-try2.lean)

## Result
Write F_n = 2^(2^n) + 1. For every n ≥ 5 and every integer a,

a^((F_n − 1)/2) = a^(2^(2^n − 1)) is not congruent to −1 modulo F_n.

So for n ≥ 5 there is no Proth or Pépin witness of any base. In particular, Pépin's test with base 3 reports "composite" for every n ≥ 5. The statement is about the whole multiplicative structure modulo F_n, not only about whether F_n is prime: the number a^((F_n−1)/2) mod F_n is never F_n − 1, whatever a is. For n = 1, 2, 3, 4 the statement is false, because a = 3 gives −1.

## How it follows from the hypothesis
1. Lemma (`fermat_witness_prime`): let k ≥ 1 and N = 2^k + 1. If some a satisfies a^(2^(k−1)) ≡ −1 (mod N), then N is prime.
2. Let q be the smallest prime factor of N. Then q ≤ N. Since N is odd, q ≠ 2, so −1 ≠ 1 in ZMod q. Otherwise 2 = 0 in ZMod q, which gives q | 2.
3. Reducing modulo q gives b^(2^(k−1)) = −1 in ZMod q, where b is the image of a. Squaring gives b^(2^k) = 1. Since b^(2^(k−1)) ≠ 1, the order of b is exactly 2^k (`orderOf_eq_prime_pow`).
4. b is not 0, so by Fermat's little theorem its order divides q − 1. Therefore 2^k ≤ q − 1, which means N ≤ q. Together with q ≤ N this gives q = N, so N is prime.
5. Main theorem: take n > 4 and suppose some a has a^(2^(2^n−1)) = −1 in ZMod F_n. Step 1 with k = 2^n says F_n is prime. The hypothesis says F_n is not prime. This contradiction proves the Result.

## Why the hypothesis is needed
For a fixed n, the Result can only hold if F_n is composite. If F_n were prime, a primitive root g mod F_n would satisfy g^((F_n−1)/2) ≡ −1. So no unconditional proof can exist for any n ≥ 5 whose F_n has not been shown composite, and the claim for all n > 4 is open, just as the hypothesis is. The step that turns compositeness into a statement about every base a is the order argument in steps 2 to 4. This argument works inside the prime factors of F_n, which the hypothesis does not mention.

```lean
/-- For every `n ≥ 5`, no residue `a` modulo `F_n = 2^(2^n)+1` satisfies
`a^((F_n - 1)/2) = -1`: Pépin/Proth witnesses never exist beyond `F_4`. -/
def Result : Prop :=
  ∀ n : ℕ, 4 < n → ∀ a : ZMod (2 ^ (2 ^ n) + 1), a ^ (2 ^ (2 ^ n - 1)) ≠ -1
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: The Lean `Result` and the English claim say the same thing. The exponent 2^(2^n − 1) equals (F_n − 1)/2, and "for every a in ZMod F_n" is the same as "for every integer a mod F_n". The English adds side remarks (base 3 gives −1 for n = 1..4, and Pépin's test reports "composite"). These are true and do not change the claim.

FROM_WILD is NO because the Result is just the hypothesis restated through a classical equivalence. For each n ≥ 1:
- **One direction (the lemma in the proof):** if some a has a^((F_n−1)/2) ≡ −1, then F_n is prime. This is the sufficiency half of Pépin's and Proth's tests, a textbook order argument.
- **The other direction:** if F_n is prime, then 3 (or any primitive root) gives −1. This is the necessity half of Pépin's test.

So for each n, "no witness exists" is exactly "F_n is composite". The proof writes no new mathematics; it only passes the hypothesis through a known lemma. The "Why the hypothesis is needed" section says as much: the Result fails for any n where F_n is prime. The Result says nothing beyond "every F_n with n > 4 is composite", written as a statement about witnesses.

NOVELTY is KNOWN because Pépin's test (1877) states that F_n is prime if and only if 3^((F_n−1)/2) ≡ −1 (mod F_n). It also says 3 can be replaced by any base k with Jacobi symbol (k|F_n) = −1, and Proth's theorem covers the converse direction. The Mizar library already has a formalization of Pépin's test. Not worth keeping.

Searched: "Pépin's test Fermat number prime iff 3^((F_n−1)/2) ≡ −1, Proth converse, any base".

Sources:
- [Pépin's test – Wikipedia](https://en.wikipedia.org/wiki/P%C3%A9pin%27s_test)
- [Pepin's Test – MathWorld](https://mathworld.wolfram.com:443/PepinsTest.html)
- [Pepin's test – Prime Pages glossary](https://primes.utm.edu/glossary/xpage/PepinsTest.html)
- [Mizar JFM: Pepin's test formalization](https://mizar.uwb.edu.pl/JFM/Vol10/pepin.abs.html)
- [Fermat number – Wikipedia](https://Www.Wikipedia.org/wiki/Fermat_prime)
