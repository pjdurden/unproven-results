# Schanuel's conjecture implies e and e^e are algebraically independent

- Hypothesis: #2 Schanuel's conjecture ([file](../../hypotheses/002-schanuel-s-conjecture.md), [Lean](../../formal/H002.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [002-schanuel-s-conjecture-implies-e-and-e-e-are-algebraically-in-try1.lean](002-schanuel-s-conjecture-implies-e-and-e-e-are-algebraically-in-try1.lean)

## Result
The field Q(e, e^e) contains two complex numbers that are algebraically independent over Q, so its transcendence degree over Q is 2. The field has only two generators, so e and e^e must be algebraically independent. In particular, e^e is transcendental. Whether e^e is transcendental is an open problem.

## How it follows from the hypothesis
1. **e is irrational.** Suppose e = q with q rational. Apply the hypothesis with n = 1 and z = (1). The list (1) is linearly independent because 1 ≠ 0. The generators are 1 and e^1 = q, and both lie in the bottom field Q. So the field they generate is Q itself. The hypothesis then gives an element f(0) that is algebraically independent, so it is transcendental. But f(0) lies in Q, so it is rational and therefore algebraic. This is a contradiction.
2. **1 and e are linearly independent over Q.** Suppose s + t·e = 0 with s and t rational. If t ≠ 0, then e = -s/t is rational, which contradicts step 1. If t = 0, then s = 0.
3. **The main step.** Apply the hypothesis with n = 2 and z = (1, e). The generators are 1, e, e^1 = e and e^e. All of them lie in Q(e, e^e). So the field the hypothesis talks about is contained in Q(e, e^e), and the two algebraically independent elements it provides lie in Q(e, e^e).

## Why the hypothesis is needed
No one knows whether e and e^e are algebraically independent, and it is not even known whether e^e is transcendental. Lindemann-Weierstrass needs algebraic exponents and Gelfond-Schneider needs algebraic bases, so neither applies here. The proof uses the conjecture twice. The case n = 1 shows that e is irrational, which the proof needs as a lemma. The case n = 2 gives the second independent element, and no known method can prove that part.

```lean
/-- `ℚ(e, e^e)` has transcendence degree `2`: it contains two complex numbers that are
algebraically independent over `ℚ`. -/
def Result : Prop :=
  ∃ f : Fin 2 → ℂ,
    (∀ i, f i ∈ IntermediateField.adjoin ℚ
      ({Complex.exp 1, Complex.exp (Complex.exp 1)} : Set ℂ)) ∧
    AlgebraicIndependent ℚ f
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** Result says that ℚ(e, e^e) contains two elements that are algebraically independent over ℚ. The field has only two generators, so its transcendence degree is at most 2. Result therefore means the same thing as "e and e^e are algebraically independent," which also gives "e^e is transcendental." The English claims nothing more than this. One small point: the English calls the transcendence of e^e "open." That is correct, since only results like "at least one of e^e and e^{e²} is transcendental" are known. It is context, not an extra claim.
- **From the wild part: no.** Result is a direct special case of the hypothesis. It plugs in n = 2 and z = (1, e) and adds one fact: 1 and e are linearly independent over ℚ. That fact needs e to be irrational, which has been known since Euler. Here it is derived from the n = 1 case only to avoid importing it, which is decoration. Result does depend on Schanuel, since nothing unconditional is known. But the proof does no work beyond the textbook instantiation, so under the rule that special cases score NO, this scores NO.
- **Novelty: known.** This is a standard textbook consequence. The algebraic independence of e, e^e, e^{e^e}, … under Schanuel is proved by induction starting from z = (1, e), the exact step used here:
  - Arizona Winter School 2008, "Some consequences of Schanuel's Conjecture": https://arxiv.org/pdf/0804.3550
  - Marques and Sondow, arXiv 1010.6216, which uses α₁ = 1, α₂ = e: https://arxiv.org/pdf/1010.6216
  - "The Schanuel Subset Conjecture implies Gelfond's Power Tower Conjecture": https://arxiv.org/pdf/1212.6931
  - Wikipedia lists e^e among the numbers Schanuel would make transcendental: https://en.wikipedia.org/wiki/Schanuel's_conjecture
- **Searches run:** I fetched the Wikipedia page and ran one web search for "Schanuel's conjecture implies e, e^e, e^{e^e} algebraically independent."
- **Verdict:** Not worth keeping as a new result. It is a correctly formalized, well-known corollary.
