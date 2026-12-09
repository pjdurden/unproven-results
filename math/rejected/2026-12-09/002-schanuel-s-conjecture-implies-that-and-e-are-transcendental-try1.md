# Schanuel's conjecture implies that π and e are transcendental

- Hypothesis: #2 Schanuel's conjecture ([file](../../hypotheses/002-schanuel-s-conjecture.md), [Lean](../../formal/H002.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [002-schanuel-s-conjecture-implies-that-and-e-are-transcendental-try1.lean](002-schanuel-s-conjecture-implies-that-and-e-are-transcendental-try1.lean)

## Result
As complex numbers, π and e are both transcendental over ℚ. Neither is a root of a nonzero polynomial with rational coefficients.

## How it follows from the hypothesis
1. **Algebraic numbers are closed under the field operations.** The algebraic elements of ℂ over ℚ form an intermediate field, `algebraicClosure ℚ ℂ`. If every generator in a set S is algebraic, then ℚ(S) lies inside this intermediate field. So every element of ℚ(S) is algebraic (`isAlgebraic_of_mem_adjoin`).
2. **The case n = 1.** Let z be a nonzero complex number. The one-element family (z) is linearly independent over ℚ. The hypothesis gives an element f of ℚ(z, e^z) that is algebraically independent over ℚ, so f is transcendental. If z and e^z were both algebraic, step 1 would make f algebraic. So z and e^z cannot both be algebraic (`not_both_algebraic`).
3. **Three small algebraic numbers.** i is a root of X² + 1, −1 is a root of X + 1, and 1 is a root of X − 1.
4. **π.** Take z = πi, which is nonzero. Euler's identity gives e^{πi} = −1, which is algebraic. By step 2, πi is transcendental. Suppose π were algebraic. Then πi lies in ℚ(π, i), and both generators are algebraic, so by step 1 πi would be algebraic. That is a contradiction.
5. **e.** Take z = 1, which is nonzero and algebraic. By step 2, e = e^1 is transcendental.

## Why the hypothesis is needed
Without the hypothesis, these two facts are the theorems of Hermite (for e) and Lindemann (for π). Their proofs need analytic estimates on auxiliary polynomials, and nothing of that kind appears here. In this argument the only source of transcendence is the hypothesis in the case n = 1. Everything else is closure of algebraic numbers under the field operations, plus Euler's identity. Without the hypothesis, nothing in the argument shows that any complex number is transcendental.

```lean
/-- `π` and `e`, viewed as complex numbers, are both transcendental over `ℚ`. -/
def Result : Prop :=
  Transcendental ℚ (Real.pi : ℂ) ∧ Transcendental ℚ (Complex.exp 1)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: The English claim and the Lean `Result` say the same thing: π and e, viewed in ℂ, are each transcendental over ℚ. Neither claims more than the other.

This should not be kept as evidence about Schanuel's conjecture, for three reasons.
- **The Result is already proven.** Hermite proved e transcendental in 1873 and Lindemann proved π transcendental in 1882. Proving them from a hypothesis adds nothing to known mathematics.
- **Only a special case of the hypothesis is used, and that case is already a theorem.** The argument applies the hypothesis only at n = 1: for nonzero z, z and e^z are not both algebraic. That is exactly the Hermite–Lindemann theorem, which was proven before Schanuel stated his conjecture. The open part of Schanuel (n ≥ 2, where n = 2 is still open) is never used. The note "Why the hypothesis is needed" is misleading. The hypothesis is needed only because the authors chose not to formalise Hermite–Lindemann, not because the result depends on the conjecture.
- **The statement is a textbook corollary of the n = 1 case.** Taking z = iπ gives π, and taking z = 1 gives e. Wikipedia's article on Schanuel's conjecture points out that n = 1 is Hermite–Lindemann and that these cases were known long before the conjecture. The truly conditional consequence that the source lists is that e and π are algebraically independent. That would need n = 2 and is not what was proven here.

Search: "Schanuel's conjecture n=1 case Lindemann-Weierstrass Hermite-Lindemann known".

Sources:
- [Schanuel's conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Schanuel%27s_conjecture)
- [Variants of Schanuel's conjecture (arXiv 1801.08765)](https://arxiv.org/pdf/1801.08765)
- [Waldschmidt, Schanuel's Conjecture colloquium notes](https://webusers.imj-prg.fr/%7Emichel.waldschmidt/articles/pdf/ColloquiumDeGiorgiSchanuelConjecture2014.pdf)
- [An abelian analogue of Schanuel's conjecture (arXiv 1811.05167)](https://arxiv.org/pdf/1811.05167)
