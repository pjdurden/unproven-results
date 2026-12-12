# Hypothesis H implies there are infinitely many Carmichael numbers with exactly three prime factors

- Hypothesis: #7 Schinzel's hypothesis H ([file](../../hypotheses/007-schinzel-s-hypothesis-h.md), [Lean](../../formal/H007.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [007-hypothesis-h-implies-there-are-infinitely-many-carmichael-nu-try1.lean](007-hypothesis-h-implies-there-are-infinitely-many-carmichael-nu-try1.lean)

## Result

There are infinitely many Carmichael numbers that are a product of three distinct primes. A Carmichael number is a composite n > 1 such that a^(n-1) ≡ 1 (mod n) for every a coprime to n. So such an n is a Fermat pseudoprime to every base coprime to it.

## How it follows from the hypothesis

1. **Irreducible linear polynomials.** For a ≠ 0, the polynomial aX + 1 is irreducible in ℤ[X]. It has degree 1, so it is not a unit. Suppose aX + 1 = f·g. The degrees add to 1, so one factor u is a constant C c. Evaluating at 0 gives 1 = u(0)·v(0), so c is a unit in ℤ, and C c is a unit in ℤ[X].
2. **Hypothesis H applies.** Take S = {6X+1, 12X+1, 18X+1}. Each polynomial is irreducible and has a positive leading coefficient. The product equals 1 at n = 0, so no prime is a fixed divisor. Hypothesis H then gives infinitely many k ∈ ℕ with 6k+1, 12k+1 and 18k+1 all prime.
3. **Converting to natural primes.** Each prime value in ℤ becomes a prime in ℕ via `Nat.prime_iff_prime_int`. Also k ≥ 1, because 6·0+1 = 1 is not prime. So the three primes are distinct and increasing.
4. **Chernick's identity.** (6k+1)(12k+1)(18k+1) - 1 = 36k(36k² + 11k + 1). So 6k, 12k and 18k, the values of p - 1 for each of the three primes p, all divide n - 1.
5. **Korselt's criterion for three primes, proved directly.** Let a be coprime to n = pqr. Then a is coprime to each of p, q and r. Fermat's little theorem (from `Nat.ModEq.pow_totient` and φ(p) = p - 1), together with (p - 1) | (n - 1), gives a^(n-1) ≡ 1 mod p. The same holds mod q and mod r. The primes are pairwise coprime, so the Chinese remainder theorem gives a^(n-1) ≡ 1 mod pqr. Also n > 1 and n is composite.
6. **Infinitely many values.** The map k ↦ (6k+1)(12k+1)(18k+1) is strictly increasing, so it is injective. It sends the infinite set from step 2 into the target set, so the target set is infinite.

## Why the hypothesis is needed

It is known without any hypothesis that there are infinitely many Carmichael numbers. But the known constructions use more and more prime factors. Whether infinitely many Carmichael numbers have exactly three prime factors is open. In the argument above, the only source of infinitely many suitable k is the claim that 6k+1, 12k+1 and 18k+1 are all prime for infinitely many k. That is a prime-pattern statement beyond current methods, and Hypothesis H is what supplies it.

```lean
/-- A Carmichael number: a composite `n > 1` with `a^(n-1) ≡ 1 (mod n)` for all `a` coprime to `n`. -/
def IsCarmichael (n : ℕ) : Prop :=
  1 < n ∧ ¬ n.Prime ∧ ∀ a : ℕ, Nat.Coprime a n → a ^ (n - 1) ≡ 1 [MOD n]

/-- There are infinitely many Carmichael numbers that are a product of three distinct primes. -/
def Result : Prop :=
  Set.Infinite {n : ℕ | IsCarmichael n ∧
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧ n = p * q * r}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English claim and the Lean `Result` say the same thing: infinitely many Carmichael numbers n = pqr with p < q < r all prime. `IsCarmichael` is the usual Fermat-pseudoprime definition: composite, n > 1, and a^(n−1) ≡ 1 mod n for every a coprime to n. The English title says "exactly three prime factors", while Lean says "three distinct primes". These agree because every Carmichael number is squarefree, and either way the Lean statement is the stronger one. The English adds nothing beyond Lean.
- **FROM_WILD:** Everything from the hypothesis that the proof needs is that 6k+1, 12k+1 and 18k+1 are prime at the same time for infinitely many k. That is a 3-tuple of linear forms, the deep prime-pattern part of H; the cases it covers (Dickson / prime k-tuples) are just as open. The rest is elementary: Chernick's identity plus Korselt's criterion. As far as I know, whether there are infinitely many three-factor Carmichael numbers is still open without assumptions. Alford–Granville–Pomerance gives infinitely many Carmichael numbers, but with an unbounded number of prime factors. So the result really does rest on the hard part of the hypothesis, and the use is not trivial or decorative. One weakness: the proof uses only one linear instance of H, which is Dickson's conjecture for 3 forms, not anything specific to H.
- **NOVELTY:** This is a classical, textbook result. Chernick (Bull. AMS, 1939) proved that (6k+1)(12k+1)(18k+1) is a Carmichael number whenever all three factors are prime. He also noted that Dickson's conjecture (a special case of H) makes the family infinite. OEIS A033502 says "Dickson's conjecture implies that this sequence is infinite, as pointed out by Chernick", and the same conditional is repeated across the literature. The Lean formalization may be new, but the mathematics is 85 years old. As a "new consequence of H" it is not worth keeping. It is only worth keeping as a formalization exercise.
- **Search:** "Chernick 1939 (6k+1)(12k+1)(18k+1) Carmichael infinitely many three prime factors conjecture". Sources:
  - [OEIS A033502](https://oeis.org/A033502)
  - [Dubner, JIS Vol. 5 (2002)](https://cs.uwaterloo.ca/journals/JIS/VOL5/Dubner/dubner6.html)
  - [arXiv 2610.24042](https://arxiv.org/pdf/2610.24042)
  - [arXiv 1305.1867](https://arxiv.org/pdf/1305.1867)
