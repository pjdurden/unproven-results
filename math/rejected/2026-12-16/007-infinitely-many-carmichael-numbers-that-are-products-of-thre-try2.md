# Infinitely many Carmichael numbers that are products of three primes in arithmetic progression

- Hypothesis: #7 Schinzel's hypothesis H ([file](../../hypotheses/007-schinzel-s-hypothesis-h.md), [Lean](../../formal/H007.lean))
- Date: 2026-12-16
- Status: REJECTED
- Lean: [007-infinitely-many-carmichael-numbers-that-are-products-of-thre-try2.lean](007-infinitely-many-carmichael-numbers-that-are-products-of-thre-try2.lean)

## Result

There are infinitely many Carmichael numbers (composite `n > 1` with `n ∣ aⁿ - a` for every integer `a`, i.e. Fermat pseudoprimes to every base) which factor as a product of three distinct primes `p < q < r` with `q - p = r - q`.

## How it follows from the hypothesis

1. A linear polynomial `C a * X + C b` with `a ≠ 0` and `a, b` coprime in `ℤ` is irreducible in `ℤ[X]`: it has degree `1`, so in any factorization one factor is a constant `C c`, and comparing the coefficients of `X⁰` and `X¹` gives `c ∣ b` and `c ∣ a`, hence `c` is a unit.
2. Apply this to `6X+1`, `12X+1`, `18X+1`, whose leading coefficients `6, 12, 18` are positive.
3. The product of the three polynomials takes the value `1` at `n = 0`, so no prime divides every value, and the fixed divisor condition holds.
4. The hypothesis yields infinitely many `k : ℕ` with `p = 6k+1`, `q = 12k+1`, `r = 18k+1` all prime (over `ℤ`, transferred to `ℕ` via `Int.prime_iff_natAbs_prime`). Since `1` is not prime, every such `k` satisfies `k ≥ 1`, so `p < q < r` and `q - p = r - q = 6k`.
5. Set `N = p q r = 1296k³ + 396k² + 36k + 1`. Then `N - 1 = 36k(36k² + 11k + 1)`, and `p - 1 = 6k`, `q - 1 = 12k`, `r - 1 = 18k` each divide `36k`, hence each divides `N - 1` (explicit cofactors `216k²+66k+6`, `108k²+33k+3`, `72k²+22k+2`).
6. Key lemma: if `s` is prime, `m ≠ 0` and `(s-1) ∣ (m-1)`, then `s ∣ aᵐ - a` for all integers `a`. Working in `ZMod s`, write `m = (s-1)t + 1`; for `x = 0` use `m ≠ 0`, otherwise `x^(s-1) = 1` by Fermat, so `xᵐ = x`.
7. Since `p, q, r` are distinct primes they are pairwise coprime in `ℤ`, so `IsCoprime.mul_dvd` upgrades the three divisibilities `p, q, r ∣ a^N - a` to `N ∣ a^N - a`.
8. `N` is composite: `p ∣ N` and `N` prime would force `p = 1` or `p = N`; the first contradicts primality of `p`, the second gives `q r = 1`, impossible for `k ≥ 1`. Also `N ≥ p > 1`.
9. The map `k ↦ (6k+1)(12k+1)(18k+1)` is strictly monotone, hence injective, so the image of the infinite set of good `k` is infinite and lands inside the target set, which is therefore infinite.

## Why the hypothesis is needed

The infinitude of Carmichael numbers with exactly three prime factors is open. The unconditional proof that there are infinitely many Carmichael numbers does not control the number of prime factors in this way, and it gives no arithmetic progression among them.

The only input here that is not elementary is step 4, the simultaneous primality of `6k+1, 12k+1, 18k+1` for infinitely many `k`, which is what the hypothesis supplies. These three forms are Chernick's classical ones. Everything after step 4 is Korselt-style divisibility together with Fermat's little theorem. The hypothesis speaks only about prime values of polynomials, while the conclusion concerns composite numbers that pass the Fermat test to every base.

```lean
/-- `n` is a Carmichael number: `n > 1`, `n` is not prime, and `n ∣ a ^ n - a` for every
integer `a`, i.e. `n` is a Fermat pseudoprime to every base. -/
def IsCarmichael (n : ℕ) : Prop :=
  1 < n ∧ ¬ n.Prime ∧ ∀ a : ℤ, (n : ℤ) ∣ a ^ n - a

/-- The number `(6k+1)(12k+1)(18k+1)`. -/
def chernick (k : ℕ) : ℕ := (6 * k + 1) * ((12 * k + 1) * (18 * k + 1))

/-- The linear polynomial `6X + 1`. -/
def Q1 : Polynomial ℤ := Polynomial.C 6 * Polynomial.X + Polynomial.C 1

/-- The linear polynomial `12X + 1`. -/
def Q2 : Polynomial ℤ := Polynomial.C 12 * Polynomial.X + Polynomial.C 1

/-- The linear polynomial `18X + 1`. -/
def Q3 : Polynomial ℤ := Polynomial.C 18 * Polynomial.X + Polynomial.C 1

/-- There are infinitely many Carmichael numbers that are a product of three distinct
primes forming an arithmetic progression. -/
def Result : Prop :=
  {n : ℕ | IsCarmichael n ∧ ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
      p < q ∧ q < r ∧ q - p = r - q ∧ n = p * q * r}.Infinite
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN

NOTES:
1. MATCH ,  The English ("infinitely many Carmichael numbers which factor as a product of three distinct primes p < q < r with q − p = r − q") is a faithful reading of `Result`: `IsCarmichael n` is the stated Korselt/Fermat-pseudoprime-to-every-base definition, and the existential gives distinct primes in AP with `n = p*q*r`. Natural subtraction in `q - p = r - q` is harmless given `p < q < r`. The English claims no more than the Lean (it does not, e.g., claim Chernick form, density, or exactly-three-prime-factors as a theorem statement, even though the proof produces Chernick triples). No overclaim.

2. FROM_WILD ,  Only the linear case of Hypothesis H (i.e. Dickson's conjecture for r = 3, applied to 6X+1, 12X+1, 18X+1) is used, and everything after is elementary Korselt + Fermat. That is an instantiation, but not a decorative or trivial one: the conclusion is about *composite* numbers passing the Fermat test to every base, which is not a restatement or special case of a prime-value statement, and the target is genuinely unreachable from known mathematics. Alford–Granville–Pomerance (1994) gives infinitely many Carmichael numbers unconditionally but with no control on ω(n); infinitude of Carmichael numbers with exactly three prime factors is open, as is the Chernick family. So the wild input is load-bearing. The one soft spot a harsher referee could press: the hypothesis is reduced to its weakest nontrivial instance (three linear forms), so this tests Dickson, not Hypothesis H's polynomial generality.

3. NOVELTY ,  KNOWN, and classically so. Chernick (1939) introduced exactly `(6k+1)(12k+1)(18k+1)` and observed that Dickson's conjecture yields infinitely many such Carmichael numbers; OEIS A033502 states this verbatim ("Dickson's conjecture implies that this sequence is infinite, as pointed out by Chernick"). Chernick also noted the conditional extension to Carmichael numbers with exactly R ≥ 3 prime factors. Banks has the stronger conditional result (arbitrarily long APs *of* Carmichael numbers, each a product of three distinct primes, in a prescribed residue class) under the prime k-tuples conjecture. The "three primes in arithmetic progression" decoration here is automatic: 6k+1, 12k+1, 18k+1 trivially have common difference 6k, so it adds nothing beyond the Chernick observation.

Verdict as referee: correct and well-posed, but it is a Lean formalization of a 1939 remark, not new mathematics. Keep only if the project's value is the formalization itself.

Sources:
- [OEIS A033502](https://oeis.org/A033502)
- [Wikipedia: Carmichael number](https://en.wikipedia.org/wiki/Carmichael_number)
- [Banks, Arithmetic progressions of Carmichael numbers in a reduced residue class](https://arxiv.org/pdf/2010.06013)
- [Wright, Carmichael Numbers with Prime Numbers of Prime Factors](https://arxiv.org/pdf/2206.07254)
- [Dubner, Carmichael numbers of the form (6m+1)(12m+1)(18m+1)](https://cs.uwaterloo.ca/journals/JIS/VOL5/Dubner/dubner6.pdf)
