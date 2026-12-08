# Hypothesis H implies that every finite list of positive rationals r_i gives infinitely many primes q with every r_i(q+1) - 1 prime

- Hypothesis: #7 Schinzel's hypothesis H ([file](../../hypotheses/007-schinzel-s-hypothesis-h.md), [Lean](../../formal/H007.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [007-hypothesis-h-implies-that-every-finite-list-of-positive-rati-try2.lean](007-hypothesis-h-implies-that-every-finite-list-of-positive-rati-try2.lean)

## Result

Take any positive rationals r_1, ..., r_k and write them over a common denominator as r_i = a_i / b, with b > 0 and every a_i > 0. Then there are infinitely many primes q such that each number r_i(q+1) - 1 is also prime. Put another way, for each i there is a prime p_i with (p_i + 1)/(q + 1) = r_i.

With a single ratio this says that every positive rational a/b equals (p+1)/(q+1) for infinitely many pairs of primes p, q. With several ratios, one prime q works for all of them at once. The ratios can be arbitrary rationals, not just integers.

## How it follows from the hypothesis

1. For a natural number a, let L_a = aX - 1 in ℤ[X]. Its value at x is a·x - 1, and its constant coefficient is -1 (`linPoly_eval`, `linPoly_coeff_zero`).
2. When a > 0, L_a has leading coefficient a > 0 (`linPoly_lc`). It is primitive, because any constant dividing it divides its constant term -1. By Gauss's lemma, L_a is irreducible in ℤ[X] exactly when its image in ℚ[X] is irreducible. That image has degree 1, so it is irreducible (`linPoly_irr`).
3. Let S = {L_b} ∪ {L_a : a ∈ A}. Every polynomial in S takes the value -1 at n = 0. So the product of the polynomials in S takes the value (-1)^|S| at 0. That value is a unit, so no prime p divides it, and the product has no fixed prime divisor.
4. Hypothesis H applied to S gives infinitely many natural numbers n at which every L_a with a ∈ A, and also L_b, takes a positive prime value. When a·n - 1 > 0 is prime in ℤ, we get a·n ≥ 1 and the natural number a·n - 1 is prime (`val_of_pos_prime`).
5. Send each such n to q = b·n - 1. This map is injective on the set from step 4, because b > 0 and b·n ≥ 1. It sends the set into the target set: q is prime, and for each a ∈ A the number p = a·n - 1 is prime and satisfies b(p+1) = b·a·n = a(q+1). An injective map from an infinite set into the target makes the target infinite.

## Why the hypothesis is needed

Take A = {2} and b = 1. The Result then says there are infinitely many primes q with 2q + 1 prime, which is the open Sophie Germain prime conjecture. Take A = {a} with b = 1 and a even. The Result then says there are infinitely many primes q with a(q+1) - 1 prime, and no case with a ≠ 1 is known. Even the single-ratio case for a general rational, that every positive rational is (p+1)/(q+1) infinitely often, is open without H. The proof does not rely on H for any one fixed pattern. It applies H to a whole family of linear forms, one for each ratio plus one for the common denominator. These forms are chosen so that the rest of the argument is routine (step 3: they all take the value -1 at 0), and a change of variables then turns the simultaneous prime values into the rational relations.

```lean
/-- For every finite list of positive rationals `a / b` (common denominator `b > 0`), there are
infinitely many primes `q` such that, for every `a` in the list, `(a / b) * (q + 1) - 1` is a
prime `p`, i.e. `b * (p + 1) = a * (q + 1)`. -/
def Result : Prop :=
  ∀ (A : Finset ℕ) (b : ℕ), 0 < b → (∀ a ∈ A, 0 < a) →
    Set.Infinite {q : ℕ | q.Prime ∧ ∀ a ∈ A, ∃ p : ℕ, p.Prime ∧ b * (p + 1) = a * (q + 1)}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** Any finite list of positive rationals can be written as a_i/b with b > 0 and every a_i > 0. Lean's `b*(p+1) = a*(q+1)` is the same condition as r_i(q+1) − 1 = p. The Finset only merges duplicate ratios, and an empty A just gives "infinitely many primes". The English claims nothing beyond what Result states.
- **From wild: no.** The result is an instance of the hypothesis with the variables renamed. It asks only for linear forms {bX − 1} ∪ {a_iX − 1} to be prime together, which is the linear-forms case of H (Dickson's conjecture). The no-fixed-prime-divisor condition is trivial because every form equals −1 at X = 0. After that the proof just sets q = bn − 1 and p_i = a_i·n − 1. All the depth sits in the instance of H for these specific forms, and the rest is bookkeeping. Under the rubric this is a special case or restatement, not something that rests on the wild part in a substantial way. The result is open without H: A = {2}, b = 1 is the Sophie Germain conjecture. But that only shows the result is hard. It doesn't show the hypothesis does real work in the derivation.
- **Novelty: known.** Schinzel and Sierpiński (1958, "Sur certaines hypothèses concernant les nombres premiers") already derived from H that every positive rational is (p+1)/(q+1), and likewise (p−1)/(q−1), for infinitely many prime pairs. This is the Schinzel–Sierpiński conjecture, closely related to Elliott's conjecture. Conroy (JIS 2001) treats the integer case under H and checks it numerically up to 10^9. The version with one q for several ratios uses the same one-line argument with more linear forms, so it's folklore. I found no source that states it separately.
- Search: "every positive rational number (p+1)/(q+1) primes Schinzel hypothesis H".

Sources:
- [Conroy, JIS Vol. 4 (2001)](https://cs.uwaterloo.ca/journals/JIS/VOL4/CONROY/conroy.html)
- [OEIS wiki: Schinzel–Sierpiński conjecture and the Calkin–Wilf tree](https://www.oeis.org/wiki/User:Peter_Luschny/SchinzelSierpinskiConjectureAndCalkinWilfTree)
- [Archivum Mathematicum 23 (1987), on Elliott's conjecture and H](https://www.dml.cz/bitstream/handle/10338.dmlcz/107284/ArchMath_023-1987-2_5.pdf)
- [Wikipedia: Schinzel's hypothesis H](https://en.wikipedia.org/wiki/Schinzel%27s_hypothesis_H)
- [MathWorld: Schinzel's Hypothesis](https://mathworld.wolfram.com/SchinzelsHypothesis.html)
