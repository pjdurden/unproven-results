# Schanuel's conjecture implies that log 2 and log 3 are algebraically independent

- Hypothesis: #2 Schanuel's conjecture ([file](../../hypotheses/002-schanuel-s-conjecture.md), [Lean](../../formal/H002.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [002-schanuel-s-conjecture-implies-that-log-2-and-log-3-are-algeb-try1.lean](002-schanuel-s-conjecture-implies-that-log-2-and-log-3-are-algeb-try1.lean)

## Result
The real numbers log 2 and log 3 are algebraically independent over ℚ. In other words, no nonzero polynomial P(X, Y) with rational coefficients satisfies P(log 2, log 3) = 0.

## How it follows from the hypothesis
1. **Integer step.** Suppose A log 2 + B log 3 = 0 with A, B integers. Split on the signs of A and B, writing a = |A| and b = |B|.
   - If A and B have the same sign, then a log 2 + b log 3 = 0. Both logarithms are positive, so a = b = 0.
   - If the signs differ, then a log 2 = b log 3. Since log is injective on the positive reals, 2^a = 3^b as natural numbers. The right side is odd, so a = 0. Then 3^b = 1, so b = 0.
2. **Rational step.** Suppose s log 2 + t log 3 = 0 with s, t rational. Clearing denominators gives an integer relation, and step 1 forces s = t = 0.
3. **Linear independence.** Take the real part of a ℚ-relation in ℂ and apply step 2. This shows (log 2, log 3) is ℚ-linearly independent in ℂ.
4. **Applying the hypothesis.** Use n = 2 and z = (log 2, log 3). The hypothesis gives two algebraically independent numbers in ℚ(log 2, log 3, e^{log 2}, e^{log 3}). Since e^{log 2} = 2 and e^{log 3} = 3, this field lies inside L = ℚ(log 2, log 3).
5. **L is algebraic over ℚ[x, y].** Here x = log 2 and y = log 3. Every element of L has the form r/s with r, s in ℚ[x, y]. If s ≠ 0, the element is a root of sX − r. This polynomial is nonzero: evaluating it at 0 and at 1 would otherwise force r = 0 and s = r.
6. **Counting.** Step 5 gives a transcendence basis u of L over ℚ with u ⊆ {x, y}. The two independent elements from step 4 show that #u ≥ 2. Therefore x and y are distinct and both belong to u, so (x, y) is algebraically independent.
7. **Back to ℝ.** The injective ℚ-algebra map ℝ → ℂ carries the independence back to the real numbers log 2 and log 3.

## Why the hypothesis is needed
Linear independence of log 2 and log 3 over ℚ is elementary, and the Gelfond–Schneider theorem shows that log 3 / log 2 is transcendental. Algebraic independence of log 2 and log 3 is still open, though. Even the transcendence of log 2 · log 3 is not known. The whole argument rests on the transcendence degree bound in step 4, and only the conjecture supplies it.

```lean
/-- `log 2` and `log 3` are algebraically independent over `ℚ`. -/
def Result : Prop := AlgebraicIndependent ℚ ![Real.log 2, Real.log 3]
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **Match.** Result formalizes exactly the English claim: log 2 and log 3 (as reals) are algebraically independent over ℚ. The claim says nothing more than that. Treating the claim as a conditional ("Schanuel implies…") matches how the Hypothesis → Result implication is set up.

**From the wild part.** The result is open without the conjecture. The truth of the result does rest on the conjecture's transcendence-degree bound, and no known theorem supplies it. But the argument just plugs in a single case: n = 2 with z = (log 2, log 3). After that the steps are routine:
- e^{log 2} = 2 and e^{log 3} = 3 are rational, so they add nothing.
- ℚ-linear independence of log 2 and log 3 is elementary: 2^a ≠ 3^b unless a = b = 0.
- The final step is bookkeeping with a transcendence basis.

So this is a direct special case of the n = 2 conjecture, the standard textbook illustration of it, not a consequence that needs real work. Your rubric says to answer NO when the hypothesis is only instantiated or the result is a special case, so the answer is NO.

**Novelty.** This exact example is a well-known corollary. Waldschmidt's lecture notes give it as the instance of the conjecture for n = 2 with x₁ = log 2, x₂ = log 3. Marques–Sondow list log 2 and log 3 among numbers that the conjecture implies are algebraically independent. More generally, the conjecture is known to imply that the logarithms of multiplicatively independent algebraic numbers are algebraically independent, and this is the simplest case of that.

Searches: "Schanuel's conjecture implies log 2 log 3 algebraically independent".

Sources:
- [Waldschmidt, Schanuel's conjecture (Colloquium De Giorgi 2014)](https://webusers.imj-prg.fr/%7Emichel.waldschmidt/articles/pdf/ColloquiumDeGiorgiSchanuelConjecture2014.pdf)
- [Waldschmidt, SchanuelEnVI](https://www.imj-prg.fr/~michel.waldschmidt/articles/pdf/SchanuelEnVI.pdf)
- [Marques–Sondow, Schanuel's conjecture and algebraic powers (arXiv:1010.6216)](https://arxiv.org/pdf/1010.6216)
- [Wikipedia: Schanuel's conjecture](https://en.wikipedia.org/wiki/Schanuel's_conjecture)
