# Schanuel's conjecture implies that e^e is not a rational function of e, so e^e is irrational

- Hypothesis: #2 Schanuel's conjecture ([file](../../hypotheses/002-schanuel-s-conjecture.md), [Lean](../../formal/H002.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [002-schanuel-s-conjecture-implies-that-e-e-is-not-a-rational-fun-try1.lean](002-schanuel-s-conjecture-implies-that-e-e-is-not-a-rational-fun-try1.lean)

## Result
Let e = exp(1). The number e^e is irrational. A stronger statement also holds: e^e is not a rational function of e with rational coefficients. In other words, there are no polynomials p and q over ℚ with q ≠ 0 such that q(e)·e^e = p(e). Whether e^e is irrational is an open problem.

## How it follows from the hypothesis
1. Apply the hypothesis with n = 1 and z₁ = 1. This family is linearly independent because 1 ≠ 0. So the field ℚ(1, e) contains an element that is algebraically independent over ℚ, which means it contains a transcendental number. If e were algebraic, the whole field would lie inside the algebraic closure of ℚ in ℂ, which is impossible. So e is transcendental.
2. Because e is transcendental, it is irrational. So 1 and e are linearly independent over ℚ: if s + t·e = 0 with t ≠ 0, then e = −s/t would be rational.
3. Suppose q(e)·e^e = p(e) with q ≠ 0. Since e is transcendental, q(e) ≠ 0, so e^e = p(e)/q(e) lies in ℚ(e). The value of any rational polynomial at e also lies in ℚ(e).
4. Apply the hypothesis with n = 2 and z = (1, e). The generators 1, e, e¹ = e and e^e all lie in ℚ(e). So ℚ(e) contains two numbers that are algebraically independent over ℚ. They stay independent when viewed as elements of ℚ(e).
5. ℚ(e) is algebraic over the ring ℚ[e]. Every element y can be written as y = p(e)/q(e). If q(e) = 0, then y = 0. Otherwise y is a root of the polynomial q(e)·X − p(e), whose coefficients lie in ℚ[e]. This polynomial is nonzero: if it were zero, evaluating it at 0 and at 1 would force q(e) = 0. So the transcendence degree of ℚ(e) is at most #{e} = 1. Step 4 needs it to be at least 2, which is a contradiction.
6. Irrationality is the special case q = 1 and p = r, a rational constant.

## Why the hypothesis is needed
No one knows whether e^e is rational, let alone whether it is a rational function of e. The classical transcendence theorems (Lindemann–Weierstrass, Gelfond–Schneider, Baker) deal with exponentials of algebraic numbers. They say nothing about e raised to the transcendental power e.

The proof uses Schanuel's conjecture twice:
- With n = 1, it gives that e is transcendental. Step 2 needs this to get linear independence.
- With n = 2, it says ℚ(e, e^e) has transcendence degree 2. This rules out e^e ∈ ℚ(e).

```lean
/-- `e^e` is irrational, and more strongly `e^e` is not a rational function of `e`
with rational coefficients: there is no relation `q(e) * e^e = p(e)` with `q ≠ 0`. -/
def Result : Prop :=
  (∀ r : ℚ, Complex.exp (Complex.exp 1) ≠ (r : ℂ)) ∧
  ∀ p q : Polynomial ℚ, q ≠ 0 →
    Polynomial.aeval (Complex.exp 1) q * Complex.exp (Complex.exp 1) ≠
      Polynomial.aeval (Complex.exp 1) p
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:
- **Match.** Result has two parts. First, e^e ≠ r for every rational r. Second, there are no p, q ∈ ℚ[X] with q ≠ 0 and q(e)·e^e = p(e). That is what the English says: "e^e is not a rational function of e, hence irrational." Writing it as q(e)·e^e = p(e) instead of e^e = p(e)/q(e) is harmless, because e is transcendental (Hermite), so q(e) ≠ 0 whenever q ≠ 0. The English doesn't claim more than Result. Its remark that the irrationality of e^e is open is correct.
- **From the wild part.** Nobody knows unconditionally whether e^e is irrational. Lindemann–Weierstrass, Gelfond–Schneider and Baker only cover exponentials of algebraic arguments, and e is not algebraic. The proof needs the n = 2 case of Schanuel with z = (1, e), which says trdeg ℚ(e, e^e) = 2. That is real use of the conjecture, not a decorative or trivial instance. One small point: the n = 1 call only re-proves that e is transcendental, which Hermite already did, so that part is redundant but does no harm. The n = 2 call does the real work.
- **Novelty: this is a textbook consequence.** Schanuel ⇒ e, e^e, e^{e^e}, … are algebraically independent. The usual induction starts from α₁ = 1, α₂ = e, and the pair case gives e^e ∉ ℚ(e) and irrationality at once. Lang states it in *Introduction to Transcendental Numbers* (1966), and it shows up again in the Arizona Winter School 2008 project "Some consequences of Schanuel's Conjecture" (arXiv:0804.3550) and in Marques–Sondow (arXiv:1010.6216). Result is weaker than the known statement: it only rules out degree-1 relations in e^e over ℚ(e), not full algebraic independence. Verdict: valid and non-trivial, but it's a weak special case of a well-known corollary. Not worth keeping as a new result.
- **Search:** "Schanuel's conjecture implies e and e^e algebraically independent" (standard mode).

Sources:
- [Some consequences of Schanuel's Conjecture (arXiv:0804.3550)](https://arxiv.org/pdf/0804.3550)
- [AWS 2008 Project (ar5iv)](https://ar5iv.arxiv.org/html/0804.3550)
- [Schanuel's conjecture and algebraic powers (arXiv:1010.6216)](https://arxiv.org/pdf/1010.6216)
- [What is a closed-form number? (arXiv:math/9805045)](https://arxiv.org/pdf/math/9805045)
- [Schanuel's conjecture – Wikipedia](https://en.wikipedia.org/wiki/Schanuel%27s_conjecture)
