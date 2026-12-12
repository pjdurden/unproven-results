# Infinitely many runs of three consecutive integers that are each a product of two primes

- Hypothesis: #7 Schinzel's hypothesis H ([file](../../hypotheses/007-schinzel-s-hypothesis-h.md), [Lean](../../formal/H007.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [007-infinitely-many-runs-of-three-consecutive-integers-that-are-try1.lean](007-infinitely-many-runs-of-three-consecutive-integers-that-are-try1.lean)

## Result
There are infinitely many natural numbers m such that m, m+1 and m+2 are each a product of two primes. For example, 33 = 3·11, 34 = 2·17 and 35 = 5·7.

## How it follows from the hypothesis
1. **Choose three linear polynomials.** Let f1 = 10X+1, f2 = 15X+2 and f3 = 6X+1. Then 3·f1(k) = 30k+3, 2·f2(k) = 30k+4 and 5·f3(k) = 30k+5. This choice comes from solving m ≡ 1 (mod 2), m ≡ 0 (mod 3) and m ≡ 3 (mod 5), which gives m ≡ 3 (mod 30).
2. **Each fi is irreducible in ℤ[X].** Suppose a linear polynomial aX+b satisfies au+bv = 1 for some integers u and v. Then it is primitive, because any constant dividing it divides both coefficients and hence divides 1. By Gauss's lemma it is irreducible over ℤ exactly when it is irreducible over ℚ, and every degree 1 polynomial over ℚ is irreducible. The Bezout witnesses are 10·0+1·1 = 1, 15·1+2·(−7) = 1 and 6·0+1·1 = 1. Each leading coefficient is positive.
3. **The product has no fixed prime divisor.** A prime dividing a finite product of values divides one of the factors; this is proved by induction on the finset. At n = 1 the values are 11, 17 and 7, so 2 divides none of them. At n = 0 the values are 1, 2 and 1, and a prime p ≠ 2 divides none of them.
4. **Apply Hypothesis H.** It gives infinitely many k with 10k+1, 15k+2 and 6k+1 all prime.
5. **Transfer the infinite set.** The map k ↦ 30k+3 is injective. It sends each such k to an m with m = 3(10k+1), m+1 = 2(15k+2) and m+2 = 5(6k+1). The image of an infinite set under an injective map is infinite.

## Why the hypothesis is needed
The argument needs three linear forms to be prime at the same k for infinitely many k. No such statement is known unconditionally. Sieve methods run into the parity barrier: they can produce almost-primes, but they cannot force every member of a tuple to be prime. The infinitude of runs of three consecutive integers that are each a product of two primes does not follow from any proven theorem. Hypothesis H supplies exactly this missing ingredient. The rest of the argument checks its side conditions and transfers the conclusion through the progression 30k+3.

```lean
/-- `m` is a product of two (not necessarily distinct) primes. -/
def IsSemiprime (m : ℕ) : Prop := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p * q

/-- There are infinitely many `m` with `m`, `m+1`, `m+2` all products of two primes. -/
def Result : Prop :=
  Set.Infinite {m : ℕ | IsSemiprime m ∧ IsSemiprime (m + 1) ∧ IsSemiprime (m + 2)}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English matches `Result` exactly. It claims infinitely many m with m, m+1 and m+2 each a product of two primes, not necessarily distinct, which is what `IsSemiprime` allows. The example 33, 34, 35 is correct. The English promises nothing beyond Result.
- **FROM_WILD.** The open status of Result does depend on an open conjecture: infinitely many triples of consecutive semiprimes are not known unconditionally. But the hypothesis is used only as a single instance. Three specific linear forms (10k+1, 15k+2, 6k+1) are fed in, so what is really used is Dickson's conjecture for one admissible 3-tuple, a special case of Hypothesis H. Everything else is routine side-condition checking: irreducibility of linear forms, a fixed-prime-divisor check at n = 0 and n = 1, and an injective transfer through 30k+3. The only real content is the CRT step that gives m ≡ 3 (mod 30). This is the textbook "prime k-tuples imply almost-prime patterns" corollary. The rubric says to answer NO when the hypothesis is used only in an instantiated way or the result is a special case, so FROM_WILD is NO.
- **NOVELTY.**
  - The triples are catalogued in OEIS A115394 (33, 34, 35, 85, 86, 87, 93, 94, 95, …), and ProofWiki lists 33, 34, 35 as the smallest triple.
  - Primepuzzles Puzzle 883 builds very large triples of exactly the shape p·q, 2·(pq+1)/2, 3·(pq+2)/3. That is the same multiply-a-prime-by-2/3/5 construction used here.
  - That Dickson's conjecture or Hypothesis H implies infinitely many runs of k consecutive semiprimes (for k ≤ 3; four in a row is impossible because one of them is divisible by 4) is standard folklore. I found no paper that states the 30k+3 instantiation word for word, but it is a direct, well-known consequence and not a new result.
- **Verdict.** Not worth keeping: it is a correct but trivial corollary of a special case.

Sources:
- [OEIS A115394](https://oeis.org/A115394)
- [ProofWiki: Smallest Sequence of Three Consecutive Semiprimes](https://proofwiki.org/wiki/Smallest_Sequence_of_Three_Consecutive_Semiprimes)
- [Primepuzzles Puzzle 883](https://primepuzzles.net/puzzles/puzz_883.htm)
- [Dickson's conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Dickson%27s_conjecture)
- [Dickson's conjecture (Prime Glossary)](https://t5k.org/glossary/xpage/DicksonsConjecture.html)
