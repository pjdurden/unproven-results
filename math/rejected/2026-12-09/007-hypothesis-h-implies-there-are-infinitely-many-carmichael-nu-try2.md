# Hypothesis H implies there are infinitely many Carmichael numbers with exactly three prime factors

- Hypothesis: #7 Schinzel's hypothesis H ([file](../../hypotheses/007-schinzel-s-hypothesis-h.md), [Lean](../../formal/H007.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [007-hypothesis-h-implies-there-are-infinitely-many-carmichael-nu-try2.lean](007-hypothesis-h-implies-there-are-infinitely-many-carmichael-nu-try2.lean)

## Result
Infinitely many natural numbers n have both of these properties:
- n = p·q·r for three primes p < q < r;
- b^n ≡ b (mod n) for every natural number b.

So n is a Carmichael number (an absolute Fermat pseudoprime) with exactly three prime factors. Alford, Granville and Pomerance proved that there are infinitely many Carmichael numbers, but their method does not bound the number of prime factors. Whether infinitely many Carmichael numbers have exactly three prime factors is still an open question.

## How it follows from the hypothesis
1. **Linear polynomials are irreducible.** For any integer a ≠ 0, the polynomial aX + 1 is irreducible in ℤ[X]. Suppose aX + 1 = g·h. Degrees add, so one factor has degree 0 and is a constant c. The constant coefficients give c·h(0) = 1, so c is a unit, and so is the factor C c. The polynomial itself is not a unit because its degree is 1.
2. **H applies to the Chernick polynomials.** Take S = {6X+1, 12X+1, 18X+1}. Each has a positive leading coefficient and is irreducible by step 1. Each one equals 1 at 0, so their product also equals 1 at 0, and no prime divides that value. So the product has no fixed prime divisor. Hypothesis H then gives an infinite set T of natural numbers k at which 6k+1, 12k+1 and 18k+1 are all prime.
3. **Reading off the primes.** For k ∈ T, the polynomial values are the integer casts of the natural numbers 6k+1, 12k+1 and 18k+1, so these are prime natural numbers. Also k ≥ 1, because 6·0+1 = 1 is not prime. This gives 6k+1 < 12k+1 < 18k+1.
4. **Arithmetic identity.** Let n = (6k+1)(12k+1)(18k+1). Then n = 36k(36k²+11k+1) + 1. So n − 1 is divisible by 6k, 12k and 18k, which are p−1, q−1 and r−1.
5. **Fermat step (Korselt's criterion, one prime at a time).** Suppose p is prime, m ≥ 1 and p−1 divides m−1. Then b^m ≡ b (mod p) for every b. If p divides b, both sides are 0 mod p. If not, Euler's theorem with φ(p) = p−1 gives b^(p−1) ≡ 1. Writing m = (p−1)t + 1 gives b^m = (b^(p−1))^t · b ≡ b.
6. **Chinese remainder step.** The three primes are distinct, so they are pairwise coprime. The three congruences mod p, q and r therefore combine into b^n ≡ b (mod pqr), which is b^n ≡ b (mod n).
7. **Infinitely many such n.** The map k ↦ (6k+1)(12k+1)(18k+1) is strictly increasing, so it is injective. The image of the infinite set T is therefore infinite. By steps 3 to 6, every number in that image is a Carmichael number with three prime factors.

## Why the hypothesis is needed
Without H, it is not known whether there are infinitely many Carmichael numbers with exactly three prime factors. The unconditional result of Alford, Granville and Pomerance needs the number of prime factors to grow. Here H supplies infinitely many k for which 6k+1, 12k+1 and 18k+1 are all prime at once, and that three-polynomial prime pattern is open. Korselt's criterion (steps 4 to 6) then turns each such k into a Carmichael number.

```lean
/-- `n` is a product of three primes `p < q < r` and satisfies Fermat's congruence
`b ^ n ≡ b (mod n)` for every base `b`: a Carmichael number with exactly three prime factors. -/
def IsCarmichaelThree (n : ℕ) : Prop :=
  ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧ n = p * q * r ∧
    ∀ b : ℕ, b ^ n ≡ b [MOD n]

/-- There are infinitely many Carmichael numbers with exactly three prime factors. -/
def Result : Prop := Set.Infinite {n : ℕ | IsCarmichaelThree n}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English statement says the same thing as `Result`: infinitely many n with n = pqr for primes p < q < r and b^n ≡ b (mod n) for every natural b. The statement is not overclaimed. "Carmichael" in the English is only a label: the Lean definition does not rule out primes, but n = pqr already guarantees n is composite, so nothing is lost. The background remarks are accurate. Alford–Granville–Pomerance does not control the number of prime factors, and whether infinitely many 3-factor Carmichael numbers exist is still open.
- **FROM_WILD:** H is applied to one instance, the three linear forms 6k+1, 12k+1, 18k+1. That instance is the r = 3 case of Dickson's conjecture, which is still open, so it is the real hard part of the argument and not decoration. `Result` is not a restatement or a special case of H. It follows from the instance through Korselt's criterion. Nothing unconditional in the literature gives `Result`. One caution: the proof only needs Dickson's conjecture for three linear forms, which is much weaker than full H. The conclusion therefore rests on a small slice of the hypothesis, though that slice is still open.
- **NOVELTY:** This is a classical result. Chernick showed in 1939 that if 6k+1, 12k+1 and 18k+1 are all prime, their product is a Carmichael number, and he noted that Dickson's conjecture would make this family infinite. The OEIS entry for the sequence states that point directly. Dubner's 2002 paper in the Journal of Integer Sequences says the same and tabulates counts. It is textbook material, and the formalization adds nothing mathematically new. It is fine to keep as a Lean formalization of a known conditional theorem, but it is not a new result.
- **Searches:** "Chernick (6k+1)(12k+1)(18k+1) Carmichael infinitely many three prime factors conditional Dickson conjecture"
- **Sources:**
  - [OEIS A033502](https://oeis.org/A033502)
  - [Dubner, JIS Vol. 5 (2002)](https://cs.uwaterloo.ca/journals/JIS/VOL5/Dubner/dubner6.html)
  - [Dubner PDF](https://cs.uwaterloo.ca/journals/JIS/VOL5/Dubner/dubner6.pdf)
  - [Wright, arXiv 2206.07254](https://arxiv.org/pdf/2206.07254)
