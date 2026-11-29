# Schanuel implies that ℚ(e, e^e) has transcendence degree at least 2

- Hypothesis: #2 Schanuel's conjecture ([file](../../hypotheses/002-schanuel-s-conjecture.md), [Lean](../../formal/H002.lean))
- Date: 2026-11-29
- Status: REJECTED
- Lean: [002-schanuel-implies-that-e-e-e-has-transcendence-degree-at-leas-try1.lean](002-schanuel-implies-that-e-e-e-has-transcendence-degree-at-leas-try1.lean)

## Result
The field ℚ(e, e^e) ⊆ ℂ has transcendence degree at least 2 over ℚ. The field has two generators, so this is the same as saying that e and e^e are algebraically independent over ℚ. This is an open problem: it is not even known whether e^e is irrational.

## How it follows from the hypothesis
1. **e is not rational.** Apply the hypothesis with n = 1 and z₁ = 1. This family is linearly independent because 1 ≠ 0. The hypothesis gives an element f₀ of ℚ(1, e) that is algebraically independent over ℚ, so f₀ is transcendental. Suppose e = q·1 for some rational q. Then both generators 1 and e lie in the bottom field ℚ, so ℚ(1, e) = ℚ. That makes f₀ rational and therefore algebraic, which is a contradiction.
2. **1 and e are linearly independent over ℚ.** Suppose s·1 + t·e = 0. If t ≠ 0, then e = (−t⁻¹s)·1, which step 1 rules out. So t = 0. Then s·1 = 0, so s = 0.
3. **Apply the hypothesis with n = 2 and z = (1, e).** The generating set is {1, e, e, e^e}. Each generator lies in ℚ(e, e^e), so ℚ(1, e, e, e^e) ≤ ℚ(e, e^e). This gives f₁ and f₂ in ℚ(e, e^e) that are algebraically independent over ℚ.
4. **Move the pair into the subfield.** Viewed as elements of ℚ(e, e^e), the pair is still algebraically independent. Composing with the injective ℚ-algebra map from the subfield into ℂ gives back the original pair.
5. **Count.** If a family indexed by ι is algebraically independent, then #ι ≤ trdeg. Since #(Fin 2) = 2, this gives 2 ≤ trdeg_ℚ ℚ(e, e^e).

## Why the hypothesis is needed
The proof uses the hypothesis twice. The n = 1 case gives the irrationality of e that step 2 needs, and the n = 2 case gives the main bound. Without Schanuel's conjecture, nothing is known about how e^e relates to ℚ(e). Hermite and Lindemann only handle exponentials of algebraic numbers, and e is not algebraic. Proving the Result without the hypothesis would show that e and e^e are algebraically independent, which is an open problem.

```lean
/-- The field `ℚ(e, e^e)` inside `ℂ`. -/
def eeField : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ ({Complex.exp 1, Complex.exp (Complex.exp 1)} : Set ℂ)

/-- `ℚ(e, e^e)` has transcendence degree at least `2` over `ℚ`,
i.e. `e` and `e^e` are algebraically independent. -/
def Result : Prop :=
  2 ≤ Algebra.trdeg ℚ eeField
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The Lean `Result` says `2 ≤ Algebra.trdeg ℚ ℚ(e, e^e)`. That is the same as saying e and e^e are algebraically independent over ℚ, which is what the English claims. The extra remark that "it is not even known whether e^e is irrational" is commentary about the problem's status, not part of the claim, and it is accurate as far as I know. The English does not claim more than the Lean states.
- **FROM_WILD:** The Result is unconditionally open, so in that sense it does depend on the conjecture. But it is a direct special case: plug n = 2, z = (1, e) into Schanuel and ℚ(1, e, e, e^e) = ℚ(e, e^e) has transcendence degree at least 2. The n = 1 step, used to show 1 and e are linearly independent over ℚ, just re-proves that e is irrational, which is already known (Euler/Hermite). Everything else is bookkeeping: moving the pair into the subfield and comparing the size of the family with trdeg. Your rule says a special case or a one-substitution use of the hypothesis counts as NO.
- **NOVELTY:** This is a standard, well-known consequence of Schanuel's conjecture. Wikipedia's Schanuel page lists e^e among the values the conjecture would show to be transcendental. A 2008 Arizona Winter School paper and the "Schanuel Subset Conjecture" paper go further: they prove e, e^e, e^{e^e}, … are all algebraically independent under Schanuel by induction. Our two-element case is the first step of that induction.
- **Verdict:** Not worth keeping. It is a textbook special case of the hypothesis.
- **Searches:** I fetched the Wikipedia page and ran one web search: "Schanuel's conjecture implies e, e^e, e^{e^e} algebraically independent".

Sources:
- [Wikipedia: Schanuel's conjecture](https://en.wikipedia.org/wiki/Schanuel's_conjecture)
- [Some consequences of Schanuel's Conjecture (arXiv 0804.3550)](https://arxiv.org/pdf/0804.3550)
- [The Schanuel Subset Conjecture implies Gelfond's Power Tower Conjecture (arXiv 1212.6931)](https://arxiv.org/pdf/1212.6931)
- [The Exponential World (arXiv 2105.05809)](https://arxiv.org/pdf/2105.05809)
- [Schanuel's conjecture and algebraic powers (arXiv 1010.6216)](https://arxiv.org/pdf/1010.6216)
