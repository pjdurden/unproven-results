# Infinitely many primes have both 2 and 10 as primitive roots

- Hypothesis: #7 Schinzel's hypothesis H ([file](../../hypotheses/007-schinzel-s-hypothesis-h.md), [Lean](../../formal/H007.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [007-infinitely-many-primes-have-both-2-and-10-as-primitive-roots-try2.lean](007-infinitely-many-primes-have-both-2-and-10-as-primitive-roots-try2.lean)

## Result
There are infinitely many primes p for which 2 and 10 both have multiplicative order exactly p - 1 modulo p, so both are primitive roots mod p. For each such prime, the decimal expansion of 1/p has the longest possible period, p - 1, which makes p a "full reptend prime". The binary expansion of 1/p has period p - 1 as well. Without an extra assumption this is open: it contains the base-10 case of Artin's primitive root conjecture.

## How it follows from the hypothesis
1. Take the two linear polynomials q(n) = 20n + 9 and p(n) = 40n + 19. In each one the two coefficients are coprime (9·9 - 4·20 = 1 and 19·19 - 9·40 = 1), so each is irreducible in ℤ[X]. The proof is direct: in any factorization one factor has degree 0, so it is a constant that divides both coefficients, so it is a unit. Both leading coefficients are positive.
2. The product has no fixed prime divisor. Its values at n = 0 and n = 1 are 171 and 1711, and 1711 - 10·171 = 1, so no prime divides both values.
3. Hypothesis H then gives infinitely many n for which q = 20n + 9 and p = 40n + 19 = 2q + 1 are both prime. The map n ↦ 40n + 19 is injective, so this gives infinitely many such primes p.
4. Fix one such pair. Since p ≡ 3 (mod 8), the supplementary law says 2 is not a square mod p. Since p ≡ 4 (mod 5), p is a square mod 5. Quadratic reciprocity (with 5 ≡ 1 mod 4) then makes 5 a square mod p. So 10 = 2·5 is not a square mod p, because otherwise 2 = 10/5 would be a square.
5. Primitive-root lemma: let p = 2q + 1 with q prime, and let a be a non-square mod p with a ≠ ±1. The order of a divides 2q, so it is 1, 2, q or 2q. Order 1 or 2 would give a² = 1, so a = ±1. Order q would give a^((p-1)/2) = 1, and Euler's criterion would then make a a square. So the order is 2q = p - 1.
6. Neither 2 nor 10 is ±1 mod p, because p ≥ 19 does not divide 1, 3, 9 or 11. Applying step 5 to a = 2 and a = 10 finishes the proof.

## Why the hypothesis is needed
Artin's conjecture is not proved for any single base. Heath-Brown showed that at least one of 2, 3, 5 is a primitive root for infinitely many primes, but his result does not say which one. No unconditional proof is known that 10, or 2 and 10 together, is a primitive root for infinitely many primes. Hypothesis H supplies infinitely many safe primes in the class 19 mod 40. For these primes, Euler's criterion and quadratic reciprocity force both 2 and 10 to have full order.

```lean
/-- There are infinitely many primes `p` modulo which both `10` and `2` are primitive roots;
equivalently, `1/p` has decimal period `p - 1` and binary period `p - 1`. -/
def Result : Prop :=
  Set.Infinite {p : ℕ | p.Prime ∧ orderOf (10 : ZMod p) = p - 1 ∧ orderOf (2 : ZMod p) = p - 1}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:
- **Match.** `Result` says there are infinitely many primes p where 10 and 2 both have order p−1 in `ZMod p`. That is what the English claims, and it claims nothing more. Small primes cause no trouble. For p = 2 and p = 5, 10 is 0 in `ZMod p`, and `orderOf 0` is 0, not p−1. For p = 3, 10 ≡ 1 has order 1, not 2. None of these sneak into the set. The talk of decimal and binary periods is the standard equivalent reading.
- **From wild.** The hypothesis is applied to one fixed pair of polynomials, 20n+9 and 40n+19. That is the linear case of Hypothesis H, which is Dickson's conjecture, here asking for infinitely many safe primes in the class 19 mod 40. Even this case is open: we cannot prove there are infinitely many Sophie Germain primes, let alone in a progression. No unconditional route to the result exists. Artin's conjecture is not proved for base 10, and Heath-Brown's theorem does not say which base works. Hooley's proof assumes GRH, which is a different hypothesis. So the result does depend on the hard part of H: infinitely many prime values of a polynomial pattern. It is a small special case, but the open content is used, not just decoration.
- **Novelty.** The derivation is classical folklore:
  - In a safe prime, every quadratic non-residue other than −1 is a primitive root.
  - p ≡ 3 (mod 8) makes 2 a non-residue.
  - Quadratic reciprocity makes 5 a residue, so 10 is a non-residue.
  
  Wikipedia's safe-prime article already says a safe prime q = 2p+1 has full decimal period when p ≡ 3, 9 or 11 (mod 20). Here p = 20n+9 ≡ 9 (mod 20). It also notes that 2 is a primitive root of safe primes with q ≡ 3 (mod 8). Taking both conditions together gives this result directly. I found no source that states "2 and 10 together, conditional on Dickson/H", but it only combines two documented facts. A hostile referee would call it a routine textbook-level corollary.
- **Verdict.** It is correct and genuinely conditional, but low value: one modulus-40 combination of known safe-prime facts. Weak keep at best.
- **Searches:** "safe prime 40n+19 both 2 and 10 primitive roots full reptend Sophie Germain"; "Sophie Germain prime p=2q+1 full reptend prime 10 primitive root quadratic reciprocity infinitely many conditional".

Sources:
- [Safe and Sophie Germain primes (Wikipedia)](https://en.wikipedia.org/wiki/Safe_and_Sophie_Germain_primes)
- [Full reptend prime (Wikipedia)](https://en.wikipedia.org/wiki/Full_reptend_prime)
- [OEIS A001913](https://oeis.org/A001913)
- [Sophie Germain prime (number.subwiki)](https://number.subwiki.org/wiki/Sophie_Germain_prime)
