# Schanuel's conjecture implies e^(π²) is transcendental

- Hypothesis: #2 Schanuel's conjecture ([file](../../hypotheses/002-schanuel-s-conjecture.md), [Lean](../../formal/H002.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [002-schanuel-s-conjecture-implies-e-is-transcendental-try1.lean](002-schanuel-s-conjecture-implies-e-is-transcendental-try1.lean)

## Result

The number e^(π²) is transcendental over ℚ. Whether this holds unconditionally is an open problem. Gelfond's theorem covers e^π, but no known unconditional method handles e^(π²).

## How it follows from the hypothesis

Suppose, for contradiction, that y = e^(π²) is algebraic over ℚ.

1. Take z = (πi, π²). These two numbers are linearly independent over ℚ. If s·πi + t·π² = 0 with s and t rational, then the real part gives t·π² = 0 and the imaginary part gives s·π = 0. Since π ≠ 0, both s and t are 0. This is `zz_linIndep`, via `pair_core`.
2. Apply the hypothesis with n = 2 and this z. It says the field T = ℚ(πi, π², e^(πi), e^(π²)) contains two elements that are algebraically independent over ℚ. They are still independent when viewed as elements of T itself (`hind'`).
3. The generators of T are exactly πi, π², −1 (because e^(πi) = −1) and y. This is `gens_cases`.
4. Let x be πi viewed as an element of T, and let B = ℚ[x]. The elements of T that are algebraic over B form an intermediate field (`algOver`).
5. Every generator lies in that intermediate field:
   - πi = x is in B.
   - π² = −x·x is in B.
   - −1 and y are algebraic over ℚ, so they are integral over B.

   So all of T is algebraic over ℚ[x] (`key`).
6. Because T is algebraic over ℚ[x], some subset of {x} is a transcendence basis of T over ℚ. So the transcendence degree of T is at most #{x} = 1 (`trdeg_upper`). The independent pair from step 2 forces the transcendence degree to be at least 2, which is a contradiction (`trdeg_contra`).

## Why the hypothesis is needed

Whether e^(π²) is transcendental is open. Lindemann–Weierstrass, Gelfond–Schneider and Baker's theorem do not apply to this number. The proof uses the hypothesis once, for n = 2 with z = (πi, π²). That instance gives two algebraically independent numbers inside a field that would have at most one transcendental generator if e^(π²) were algebraic. Everything else in the proof is transcendence-degree counting.

```lean
/-- The number `e^{π²}` is transcendental over `ℚ`. -/
def Result : Prop := Transcendental ℚ (Complex.exp ((Real.pi : ℂ) ^ 2))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:
- **MATCH.** `Result` says `Transcendental ℚ (Complex.exp ((π:ℂ)^2))`, and the English says e^(π²) is transcendental over ℚ. The extra claim that this is open unconditionally is also correct. Gelfond–Schneider gives e^π, and Nesterenko (1996) gives the algebraic independence of π and e^π. Neither covers e^(π²).
- **FROM_WILD (YES, but a thin one).** Nobody can prove e^(π²) transcendental without assuming something, so the result really does depend on Schanuel. Lindemann–Weierstrass, Gelfond–Schneider and Baker don't reach it. The weak point is how little the hypothesis is used: one instance, n = 2 with z = (iπ, π²). Since e^(iπ) = −1 and π² = −(iπ)², the field is ℚ(iπ, e^(π²)). Schanuel says its transcendence degree is at least 2, so e^(π²) has to be transcendental. That's a two-line corollary of the n = 2 case. It uses the content of the conjecture, which is why I answered YES. But a stricter reading of "instantiated / special case" would make this NO, and I'd count it as borderline.
- **NOVELTY: KNOWN.** Wikipedia's Schanuel's conjecture article, in its section on specific transcendence results, lists e^(π²) among the numbers the conjecture would prove transcendental, along with e^e, π^e, π^π and log π. This is a standard textbook consequence, not a new result. The Lean proof is a clean formalization of a known corollary and nothing more.
- **Verdict:** the hypothesis is used correctly and the statement matches, but there's nothing new here. Keep it only as a formalization exercise, not as a research finding.

Sources:
- [Wikipedia: Schanuel's conjecture](https://en.wikipedia.org/wiki/Schanuel%27s_conjecture)
- [nLab: Schanuel's conjecture](https://ncatlab.org/nlab/show/Schanuel%27s+conjecture)
- [Schanuel's conjecture and algebraic powers (arXiv 1010.6216)](https://ar5iv.labs.arxiv.org/html/1010.6216)
- [Variants of Schanuel's conjecture (arXiv 1801.08765)](https://arxiv.org/pdf/1801.08765)
