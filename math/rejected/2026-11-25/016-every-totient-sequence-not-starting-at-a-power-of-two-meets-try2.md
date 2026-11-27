# Every totient sequence not starting at a power of two meets a multiple of 3, 5, 17, 257 or 65537, within log2(n/3) steps

- Hypothesis: #16 F4 is the last Fermat prime ([file](../../hypotheses/016-f4-is-the-last-fermat-prime.md), [Lean](../../formal/H016.lean))
- Date: 2026-11-25
- Status: REJECTED
- Lean: [016-every-totient-sequence-not-starting-at-a-power-of-two-meets-try2.lean](016-every-totient-sequence-not-starting-at-a-power-of-two-meets-try2.lean)

## Result
Let n ≥ 1 be an integer that is not a power of two, and form n, φ(n), φ(φ(n)), and so on. Then for some k with 3·2^k ≤ n, the k-th iterate shares a factor with the single number 2^32 − 1 = 3·5·17·257·65537.

So the five known Fermat primes cannot be avoided by iterating Euler's function. Any starting number, whatever its prime factors, reaches a multiple of one of them, in at most log2(n/3) steps.

## How it follows from the hypothesis
1. (`pow_or_odd`) A positive integer is a power of two or has an odd prime factor.
2. (`fermat_exp`) If 2^m + 1 is prime and m > 0, then m is a power of two. Otherwise m = qc with q an odd prime, and 2^c + 1 is a proper divisor.
3. (`seed`) If p is an odd prime and p − 1 is a power of two, then p = 2^(2^j) + 1. The hypothesis forces j ≤ 4, so p divides 2^32 − 1.
4. (`key`) Strong induction on an odd prime p shows that every multiple n of p has an iterate φ^k(n) sharing a factor with 2^32 − 1, with 3·2^k ≤ p.
   - If p − 1 is a power of two, take k = 0 by step 3.
   - Otherwise choose an odd prime q dividing p − 1. Since p − 1 divides φ(n), q divides φ(n). Parity gives 2q + 1 ≤ p. Apply induction to q and φ(n). Each descent costs one iteration and at least halves the prime, which gives the bound.
5. (`main`) If n is not a power of two, it has an odd prime factor p ≤ n, and step 4 applies.

## Why the hypothesis is needed
The descent along prime factors of p − 1 stops exactly at Fermat primes. A further Fermat prime P would be a counterexample: P is coprime to 2^32 − 1, and all its later iterates are powers of two. The theorem `reverse` proves this, so Result cannot be proved without settling the hypothesis. The hypothesis concerns only primes that are one more than a power of two, while Result concerns the totient sequence of every integer. The two are linked by the induction in step 4.

I had no Lean tool available here, so this code has not been compiled.

```lean
/-- For every positive `n` that is not a power of two, some iterate `φ^[k] n` of Euler's
totient, with `3 * 2 ^ k ≤ n`, shares a factor with `2 ^ 32 - 1 = 3 * 5 * 17 * 257 * 65537`. -/
def Result : Prop :=
  ∀ n : ℕ, 0 < n → (∀ m : ℕ, n ≠ 2 ^ m) →
    ∃ k : ℕ, 3 * 2 ^ k ≤ n ∧ ¬ Nat.Coprime (Nat.totient^[k] n) (2 ^ 32 - 1)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND

NOTES:

**MATCH.**
- The quantifiers agree: n > 0, n not a power of two, some k with 3·2^k ≤ n, and gcd(φ^k(n), 2^32−1) > 1.
- "Within log2(n/3) steps" is the Lean bound. Since 2^32−1 = 3·5·17·257·65537, sharing a factor with it means being divisible by one of those primes.
- Minor sloppiness: "Any starting number … reaches a multiple" literally includes powers of two. The preceding sentence excludes them, so I do not fail it on that.
- The `reverse` theorem and the necessity remarks are commentary. They are not part of Result and I did not see their Lean code.

**FROM_WILD.**
- Result does need the hypothesis. A sixth Fermat prime P is itself a counterexample: φ^0(P) = P is coprime to 2^32−1, and all later iterates are powers of two.
- Conversely, the hypothesis gives Result, so Result is equivalent to the hypothesis. The equivalence is shallow in both directions.
- All the totient content is unconditional. The same induction, with no hypothesis, proves: "for every n that is not a power of two, some φ^k(n) with 3·2^k ≤ n is divisible by a Fermat prime." The descent goes from p to an odd prime q dividing p−1 and stops exactly when p−1 is a power of two. The bound comes from 2q+1 ≤ p. None of this uses the finiteness of Fermat primes.
- The hypothesis enters once, in `seed`, to replace "is a Fermat prime" with "divides 2^32−1". That relabels a known set inside an unconditional theorem. It is the same pattern as the conditional already listed with the hypothesis (constructible odd polygons form a finite list).
- In the other direction, taking n = P returns "there is no Fermat prime beyond F4" in one line. So Result is the hypothesis dressed in an elementary totient lemma. The doubly exponential growth and the infinite tail of composites F_n (n > 4) do no work beyond the substitution.
- This counts as decorative or instantiated use, close to a restatement. The "unsure means NO" rule points the same way.

**NOVELTY.**
- I found no source for the exact conditional statement (gcd with 2^32−1, bound 3·2^k ≤ n). My search was limited: three web searches and two pages opened. The other links below were seen only as search results.
- The unconditional core was stated informally, without proof, in 2008: "a finite number of phi-iterations on m will lead to a number with a factor which is a Fermat prime." The thread may restrict which m it means; I saw only the quoted extract.
- The base fact, that a power-of-two φ(x) forces every odd prime factor of x to be a Fermat prime, appeared in the search results and is classical (the Gauss–Wantzel argument). That fact already gives the unconditional core: look at the last iterate before the first power of two.
- So NOT FOUND applies to the literal statement only. I would not credit the mathematics as new.

Searches:
1. Iterated totient sequence, every n not a power of two, iterate divisible by a Fermat prime 3, 5, 17, 257, 65537.
2. Iterates of φ, descent through p−1 ending at a Fermat prime, Pratt tree, Shapiro class.
3. OEIS, iterating φ to the first power of 2, Fermat primes, 2^32−1.

Sources:
- [Physics Forums, Iteration of Euler's phi function (2008; opened)](https://www.physicsforums.com/threads/iteration-of-eulers-phi-function.240354/)
- [OEIS A049115, iterations of φ to reach a power of 2 (opened; no Fermat-prime comment)](https://oeis.org/A049115)
- [OEIS A049117 (search result only)](https://oeis.org/A049117/internal)
- [arXiv 2508.05698, Iteration Sums of the Euler Totient Function Regarding Powers of Fermat Primes (search result only; about sums of iterates)](https://arxiv.org/abs/2508.05698)
- [Noe, J. Integer Sequences 11, on Shapiro classes (search result only)](https://emis.univie.ac.at/journals/JIS/VOL11/Noe/noe080107.pdf)
- [arXiv 1907.09847, Sparse subsets of the natural numbers and Euler's totient function (search result only)](https://arxiv.org/pdf/1907.09847)
