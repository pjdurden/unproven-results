# Schanuel's conjecture implies that e^e is transcendental

- Hypothesis: #2 Schanuel's conjecture ([file](../../hypotheses/002-schanuel-s-conjecture.md), [Lean](../../formal/H002.lean))
- Date: 2026-12-01
- Status: REJECTED
- Lean: [002-schanuel-s-conjecture-implies-that-e-e-is-transcendental-try1.lean](002-schanuel-s-conjecture-implies-that-e-e-is-transcendental-try1.lean)

## Result

The number e^e = exp(exp 1) is transcendental over ℚ.

Without the hypothesis this problem is open. It is not even known whether e^e is irrational.

## How it follows from the hypothesis

1. **A rank bound inside a generated field** (`preT`, `lift_mem_adjoin`, `isAlg_over_preT`, `alg_of_coe`, `card_bound`). Let L = ℚ(T) ⊆ ℂ, and let s be the copy of T inside L.
   - Every element of L has the form r/q, where r and q lie in the ring ℚ[T]. Both lift to ℚ[s] inside L.
   - So every x in L is a root of the linear polynomial q·X − r, which is nonzero when q ≠ 0. This makes L algebraic over ℚ[s].
   - Mathlib then supplies a transcendence basis t ⊆ s of L over ℚ, with #t = trdeg(L).
   - Elements of t are transcendental. An element of L is algebraic over ℚ exactly when its image in ℂ is. So if every element of T outside a set U is algebraic, the map from t to U is a well-defined injection.
   - Any n algebraically independent complex numbers lying in L stay independent when viewed inside L. Therefore n ≤ trdeg(L) = #t ≤ #U.
2. **e is transcendental** (`e_transcendental`). Apply the hypothesis with n = 1 and z = (1). The family (1) is ℚ-linearly independent, and its generators are {1, e}. If e were algebraic, step 1 with U = ∅ would give 1 ≤ 0.
3. **1 and e are ℚ-linearly independent** (`core_e`, `linIndep_one_e`). Suppose s + t·e = 0 with s and t rational.
   - If t ≠ 0, then e is a root of the nonzero polynomial tX + s. This contradicts step 2.
   - If t = 0, then s = 0.
4. **Conclusion** (`main`). Apply the hypothesis with n = 2 and z = (1, e). The generators are 1, e, e and e^e. If e^e were algebraic, every generator other than e would be algebraic. Step 1 with U = {e} would then give 2 ≤ 1.

## Why the hypothesis is needed

Whether e^e is transcendental, or even irrational, is an open problem, and Mathlib proves nothing about it. The proof uses the hypothesis twice:
- The n = 1 case gives the transcendence of e. This supplies the linear independence that the n = 2 case needs.
- The n = 2 case forces ℚ(1, e, e^e) to have transcendence degree 2. That is impossible if e^e is algebraic, because the field would then be algebraic over ℚ(e), whose transcendence degree is at most 1.

```lean
/-- `e^e = exp (exp 1)` is transcendental over `ℚ`. -/
def Result : Prop :=
  Transcendental ℚ (Complex.exp (Complex.exp 1))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:
- **Match.** Result is `Transcendental ℚ (Complex.exp (Complex.exp 1))`, which says e^e is transcendental over ℚ. That is exactly the English claim. The Lean Hypothesis is a faithful encoding of Schanuel: "trdeg ≥ n" is stated as "the adjoined field contains n algebraically independent elements", which is equivalent. Nothing extra is claimed. The English remark that it is not known whether e^e is even irrational is correct and doesn't widen the claim.
- **From the wild part.** e^e being transcendental, or even irrational, is a genuinely open problem. Known results such as Lindemann–Weierstrass, Gelfond–Schneider and Baker don't reach it, so the result can't come from known mathematics. The hypothesis does real work. The n=1 case gives that e is transcendental (already known, but here it comes out of the hypothesis). The n=2 case applied to (1, e) is the step that matters, and it is a real use of Schanuel, not decorative. You could object that this is only an instantiation, but any conditional consequence of Schanuel instantiates it at specific z, and the instantiated statement (trdeg ℚ(e, e^e) = 2) is itself open. So I'm answering YES. The modelling assumptions don't add anything that makes it trivial.
- **Novelty.** This is a textbook consequence. Wikipedia's Schanuel's conjecture page lists e^e among the numbers the conjecture would prove transcendental (https://en.wikipedia.org/wiki/Schanuel's_conjecture). The standard folklore is stronger: Schanuel implies e, e^e, e^{e^e}, … are algebraically independent (see Lang and Ribenboim, and the "Schanuel's conjecture consequences" literature). This result is a weak special case of that. The Lean formalization is correct but adds no mathematical news. It's worth keeping only as a formalization exercise, not as a new result.
