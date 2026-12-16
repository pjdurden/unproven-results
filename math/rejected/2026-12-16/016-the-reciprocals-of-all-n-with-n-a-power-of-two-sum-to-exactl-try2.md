# The reciprocals of all n with φ(n) a power of two sum to exactly 4869735552/1431655765

- Hypothesis: #16 F4 is the last Fermat prime ([file](../../hypotheses/016-f4-is-the-last-fermat-prime.md), [Lean](../../formal/H016.lean))
- Date: 2026-12-16
- Status: REJECTED
- Lean: [016-the-reciprocals-of-all-n-with-n-a-power-of-two-sum-to-exactl-try2.lean](016-the-reciprocals-of-all-n-with-n-a-power-of-two-sum-to-exactl-try2.lean)

## Result
Let S be the set of positive integers n for which Euler's φ(n) is a power of two. By the Gauss-Wantzel theorem, for n ≥ 3 these are exactly the n for which the regular n-gon can be built with straightedge and compass. S also contains 1 and 2.

Then the infinite series of 1/n over all n in S converges to the rational number

4869735552/1431655765 = 3.40147...

Removing the terms 1 and 1/2, the reciprocals of the side counts of all constructible regular polygons sum to this number minus 3/2, about 1.90147. The Gauss-Wantzel theorem is used only for this geometric reading. The Lean statement is about φ.

## How it follows from the hypothesis
1. **Primes.** Let p be an odd prime with p - 1 = 2^i. Write i = 2^m t with t odd. Then 2^(2^m) + 1 divides 2^i + 1 = p, so p = 2^(2^m) + 1. The hypothesis forces m ≤ 4, so p is one of 3, 5, 17, 257, 65537.
2. **Structure of S.** Let φ(n) be a power of two and write n = 2^a m with m odd. For every d dividing m, φ(d) divides φ(n), so φ(d) is a power of two.
   - Taking d = p prime, step 1 puts p in the list of five.
   - Taking d = p², p would divide a power of two, which is impossible for odd p. So m is squarefree.
   - Hence n = 2^a times the product of a subset s of {3, 5, 17, 257, 65537}.
3. **Converse membership.** Every such product lies in S, by induction on s using multiplicativity of φ.
4. **Uniqueness.** The pair (a, s) is determined by n: compare powers of two, then prime divisors.
5. **Summation.** The series becomes a geometric series times a finite sum over subsets. The finite sum factors as an Euler product:
   2 · (1 + 1/3)(1 + 1/5)(1 + 1/17)(1 + 1/257)(1 + 1/65537) = 4869735552/1431655765.

## Why the hypothesis is needed
Steps 3, 4 and 5 are unconditional, and they show that the numbers 2^a · ∏ s already contribute exactly 4869735552/1431655765. If some 2^(2^n) + 1 with n > 4 were prime, it would be a further member of S with a positive reciprocal, and the series could not have the stated sum. So the stated value is correct only if no such prime exists. The theorem `reverse` proves this, which makes the evaluation of the series equivalent to the hypothesis. An unconditional proof of the Result would therefore settle the open problem.

```lean
/-- Positive integers whose totient is a power of two. For `n ≥ 3` these are, by Gauss and
Wantzel, the numbers of sides of the constructible regular polygons. -/
def PolygonSet : Set ℕ := {n | 0 < n ∧ ∃ k : ℕ, Nat.totient n = 2 ^ k}

/-- The reciprocals of all positive integers whose totient is a power of two
have the exact rational sum `4869735552 / 1431655765`. -/
def Result : Prop :=
  HasSum (fun n : PolygonSet => (1 : ℝ) / ((n : ℕ) : ℝ)) (4869735552 / 1431655765)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**Verdict: not worth keeping.** The exact result, including the same fraction and the same condition, has been in OEIS since 2010.

**MATCH**
- `PolygonSet` is the set of positive n with φ(n) a power of two. `HasSum` over it with value 4869735552/1431655765 is exactly the headline claim.
- I recomputed the constant by hand: 2·(4/3)(6/5)(18/17)(258/257)(65538/65537) = 4869735552/1431655765 ≈ 3.40147.
- The text also makes claims outside `Result`: the Gauss-Wantzel reading, the "minus 3/2" remark and the `reverse` equivalence. It says the geometric reading is not in the Lean statement, and it credits the equivalence to a separate theorem. I was not shown `reverse`, so I can't confirm its Lean statement.

**FROM_WILD**
- The dependence is real. The result does not follow from known mathematics, and one more Fermat prime would make it false. The hypothesis is also used in full, not just in one instance.
- It fails on the "restatement" criterion. Unconditionally, the sum of 1/n over S equals 2·∏(1 + 1/p) over all Fermat primes p. This is a routine Euler product using the classical structure of S.
- The stated value therefore says only that the product has no factors beyond F4, which is the hypothesis itself. The submission says as much when it calls the evaluation "equivalent to the hypothesis".
- This is a judgement call. If you count an equivalent reformulation as a real consequence, this would be YES. Your rules say NO for restatements and NO when unsure. The novelty failure sinks it either way.

**NOVELTY**
- **Direct hit:** OEIS A003401 (constructible polygons), formula section, credited to Vladimir Shevelev and T. D. Noe, Dec 01 2010. It says that if there are only five Fermat primes, "then we have exactly: Sum_{n>=1} 1/a(n)= 2*Product_{k=0..4} (1+1/F_k) = 4869735552/1431655765 = 3.40147098978....". This is the same set, hypothesis, product and fraction. https://oeis.org/A003401
- **Confirmation:** an OEIS search for 4869735552 returns only A003401, with the same formula line. https://oeis.org/search?q=4869735552&fmt=text
- **Odd-sided version:** OEIS A045544 has a formula by Amiram Eldar, Jan 22 2022: Sum 1/a(n) = -1 + Product(1 + 1/A019434(n)) = 0.7007354948..., with an equality condition "if there are only five Fermat primes". https://oeis.org/A045544

**Searches**
- A web search for "4869735552/1431655765" returned nothing relevant.
- A web search for the sum of reciprocals of constructible polygon numbers led to the OEIS, Wikipedia and MathWorld pages on constructible polygons.
- I read the OEIS pages through a fetch tool that extracts text, not as raw pages. Two separate fetches agreed on the A003401 formula and fraction.
