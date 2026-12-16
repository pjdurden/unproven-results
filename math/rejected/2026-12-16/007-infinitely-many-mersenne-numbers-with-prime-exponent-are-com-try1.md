# Infinitely many Mersenne numbers with prime exponent are composite

- Hypothesis: #7 Schinzel's hypothesis H ([file](../../hypotheses/007-schinzel-s-hypothesis-h.md), [Lean](../../formal/H007.lean))
- Date: 2026-12-16
- Status: REJECTED
- Lean: [007-infinitely-many-mersenne-numbers-with-prime-exponent-are-com-try1.lean](007-infinitely-many-mersenne-numbers-with-prime-exponent-are-com-try1.lean)

## Result
There are infinitely many primes `p` for which the Mersenne number `2^p - 1` is **not** prime. No unconditional proof of this is known, just as none is known for the infinitude of Mersenne primes.

## How it follows from the hypothesis
1. Take the two polynomials `P1 = 4X + 3` and `P2 = 8X + 7`. Each is linear with coprime coefficients (`1*4 - 1*3 = 1`, `1*8 - 1*7 = 1`). In any factorization one factor is a constant `c`. Comparing values at `0` and `1` shows that `c` divides both coefficients, so `c` is a unit. Hence both polynomials are irreducible in `ℤ[X]`, and their leading coefficients `4` and `8` are positive.
2. The product `P1 * P2` has no fixed prime divisor. At `p = 2` the value at `0` is `21`. At `p = 3` the value at `2` is `253`. For any other prime `p = 2k+1`, evaluating at `k` gives `(2p+1)(4p+3) = p*(16k+18) + 3`, so `p` dividing it would force `p ∣ 3`, i.e. `p = 3`.
3. The hypothesis therefore yields infinitely many `n` with `4n+3` and `8n+7` both prime. Discard `n = 0`. Since `n ↦ 4n+3` is injective, infinitely many primes arise this way.
4. Put `p = 4n+3` and `q = 8n+7`, so `q = 2p+1` is prime and `q ≡ 7 (mod 8)`.
5. By the supplementary law for the quadratic character of `2` (Mathlib's `ZMod.exists_sq_eq_two_iff`), `2` is a square mod `q`: `2 = a*a` in `ZMod q`, with `a ≠ 0` since `q ∤ 2`.
6. Since `q - 1 = 2p`, Fermat's little theorem gives `2^p = a^(2p) = a^(q-1) = 1` in `ZMod q`, i.e. `q ∣ 2^p - 1`.
7. For `n ≥ 1` one has `q = 8n+7 < 2^(4n+3) - 1`, proved from `n < 2^n` and `2^(n+1) ≤ 2^(4n)`. So `2^p - 1` has a divisor strictly between `1` and itself, hence is not prime.

## Why the hypothesis is needed
The argument needs infinitely many prime pairs `(p, 2p+1)` with `p ≡ 3 (mod 4)`, a Sophie Germain type statement that is itself open. Sieve methods give upper bounds for such pairs, not their infinitude. No unconditional argument is known that rules out `2^p - 1` being prime for all but finitely many primes `p`. Steps 4 to 7 are ordinary number theory. Step 3, the simultaneous primality of two linear forms at infinitely many integers, is exactly the wild content of Hypothesis H.

```lean
/-- The linear polynomial `4X + 3`. -/
def P1 : Polynomial ℤ := Polynomial.C 4 * Polynomial.X + Polynomial.C 3

/-- The linear polynomial `8X + 7`. -/
def P2 : Polynomial ℤ := Polynomial.C 8 * Polynomial.X + Polynomial.C 7

/-- There are infinitely many primes `p` such that the Mersenne number `2 ^ p - 1`
is composite. -/
def Result : Prop :=
  {p : ℕ | p.Prime ∧ ¬ Nat.Prime (2 ^ p - 1)}.Infinite
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN

NOTES:

**Verdict:** not worth keeping as a new result. It is a correct formalization of a textbook conditional corollary.

**MATCH**
- `Result` says the set of primes `p` with `2^p - 1` not prime is infinite, which is the English claim.
- Natural-number subtraction is harmless because `2^p ≥ 1`. "Not prime" means composite here, since `2^p - 1 ≥ 3` for every prime `p`.
- The "no unconditional proof is known" remark is commentary and not part of `Result`. OEIS A054723 supports it.

**FROM_WILD**
- The result is open unconditionally, so it does not follow from known mathematics.
- I see no modelling loophole. The Lean hypothesis is a faithful form of Hypothesis H. The empty set `S` gives only a trivially true instance.
- The hypothesis supplies the essential step, infinitely many `n` with `4n+3` and `8n+7` both prime. That is an open Sophie Germain type statement.
- The conclusion is not a restatement or special case of H. Getting to it needs the quadratic character of 2, Fermat's little theorem and a size bound.
- **Caveat:** H is applied to only one pair of linear polynomials. Dickson's conjecture for that pair is enough, so the nonlinear strength of H is never used. I still answer YES, because simultaneous primality of two linear forms is itself wild and open.

**NOVELTY**
- The result and its route are both already known:
  - OEIS A054723 (primes `p` with `2^p - 1` composite) says no proof of infinitude is known. It adds that infinitude follows from a conjecture of Dickson, citing Ribenboim, *The New Book of Prime Number Records*, p. 378.
  - Search results also state that infinitely many composite Mersenne numbers would follow from infinitely many Sophie Germain primes `≡ 3 (mod 4)`. That is the same mechanism used here.
  - They also list this as a consequence of Dickson's conjecture, which is the linear case of H.
- The divisibility fact (`p ≡ 3 mod 4` and `2p+1` prime imply `2p+1 ∣ 2^p - 1`) is classical, due to Euler and Lagrange. I am stating that attribution from memory.
- I did not look for an earlier Lean formalization, so KNOWN refers to the mathematics only.

**Searches** (two web searches; I relied on the returned summaries and did not open the pages or check Ribenboim directly)
1. Infinitely many composite Mersenne numbers with prime exponent, Schinzel's hypothesis H, Sophie Germain primes `p ≡ 3 mod 4`
2. Infinitely many primes `p` with `2^p - 1` composite, conditional on Dickson's conjecture, `4n+3` and `8n+7` both prime

**Sources** (the summaries did not tie every statement to a specific page; only the OEIS attribution is explicit)
- [OEIS A054723](https://oeis.org/A054723)
- [Mersenne prime (Wikipedia)](https://en.wikipedia.org/wiki/Mersenne_prime)
- [Dickson's conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Dickson%27s_conjecture)
- [Dickson's conjecture (PrimePages)](https://t5k.org/glossary/xpage/DicksonsConjecture.html)
- [Notes on Dickson's Conjecture (arXiv 0906.3850)](https://arxiv.org/pdf/0906.3850)
- [Infinitely many composites (Mathematical Gazette)](https://www.cambridge.org/core/journals/mathematical-gazette/article/infinitely-many-composites/A522BC5767166463A1B00FECE6B68BD4)
- [Schinzel's hypothesis H (Wikipedia)](https://en.wikipedia.org/wiki/Schinzel%27s_hypothesis_H)
