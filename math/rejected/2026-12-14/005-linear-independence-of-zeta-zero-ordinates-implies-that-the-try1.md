# Linear independence of zeta-zero ordinates implies that the ordinates form a Sidon set

- Hypothesis: #5 Linear independence of zeta zeros ([file](../../hypotheses/005-linear-independence-of-zeta-zeros.md), [Lean](../../formal/H005.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [005-linear-independence-of-zeta-zero-ordinates-implies-that-the-try1.lean](005-linear-independence-of-zeta-zero-ordinates-implies-that-the-try1.lean)

## Result
Take any four positive ordinates a, b, c, d of nontrivial zeros of the Riemann zeta function (zeros with real part strictly between 0 and 1), repetitions allowed. If a + b = c + d, then {a, b} = {c, d} as multisets. Equivalently, every real number can be written in at most one way as a sum of two ordinates, up to the order of the terms. So the set of ordinates is a Sidon set. Two special cases follow:
- It has no three-term arithmetic progression a < b < c with a + c = 2b.
- All differences γ − γ' between distinct ordinates are distinct.

## How it follows from the hypothesis
1. Write the four ordinates as elements x, y, z, w of the index set `zetaZeroOrdinates`. Under the linear combination map ℚ-finsupp → ℝ, the formal sum `single x 1 + single y 1` maps to a + b, and `single z 1 + single w 1` maps to c + d. Both images are equal by assumption.
2. Mathlib defines linear independence as injectivity of this map. So the hypothesis gives an equality of formal sums: `single x 1 + single y 1 = single z 1 + single w 1`.
3. Case a = c: cancel `single x 1` on both sides. This leaves `single y 1 = single w 1`, so y = w and b = d.
4. Case a = d: swap the terms on the right and cancel `single x 1`. This gives y = z, so b = c.
5. Case a ≠ c and a ≠ d: evaluate both formal sums at x. The left side is at least 1. The right side is 0, because both of its terms are supported away from x. That is a contradiction, which rules out this case.

## Why the hypothesis is needed
Nothing unconditional rules out an additive coincidence γ₁ + γ₂ = γ₃ + γ₄ among zeta zeros. The zeros can be computed numerically, but no known structural reason stops them from satisfying such integer relations. In particular, a three-term arithmetic progression among the ordinates has not been excluded. The only thing that forces every such coincidence to be trivial is the absence of all rational relations among the ordinates, which is exactly what the hypothesis says. The argument uses this through injectivity of the formal linear combination map. For a general set of positive reals the result fails: {1, 2, 3} has 1 + 3 = 2 + 2.

```lean
/-- The positive ordinates of the nontrivial zeros of zeta form a Sidon set:
every pairwise sum determines its two summands up to order. -/
def Result : Prop :=
  ∀ a ∈ zetaZeroOrdinates, ∀ b ∈ zetaZeroOrdinates,
  ∀ c ∈ zetaZeroOrdinates, ∀ d ∈ zetaZeroOrdinates,
    a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH.** The English text says what `Result` says. Four ordinates from `zetaZeroOrdinates`, with repeats allowed, and a + b = c + d gives {a,b} = {c,d}. The two corollaries are correct special cases. Excluding 3-term APs is the case b = c. Distinct differences works because γ₁−γ₂ = γ₃−γ₄ means γ₁+γ₄ = γ₂+γ₃, which forces γ₁ = γ₃ and γ₂ = γ₄ once γ₁ ≠ γ₂. The Lean set includes any off-line zeros in the strip, and so does the English. The claim does not go past the formal statement.
- **FROM_WILD: NO.** The result is a special case of the hypothesis. Linear independence over ℚ rules out every nontrivial rational relation. A Sidon relation a + b − c − d = 0 is just one with coefficients in {−2,…,2} and at most 4 terms. The proof sets up two finsupps, applies injectivity, and does a three-way case split. That uses the hypothesis directly on one specific relation, which is the trivial use the rubric excludes. None of the depth of LI (Kronecker/Weyl equidistribution, Ingham's oscillation argument) is involved. The "why the hypothesis is needed" section is true: an unconditional Sidon property is open. But that only shows the result is a weaker open statement, not a consequence that needs the hypothesis in any real way. Calling it "Linear independence ⇒ Sidon" just relabels LI restricted to relations of length 4.
- **NOVELTY.** I didn't find the "Sidon set" wording anywhere. The content is folklore, though. LI has always been understood to exclude all such additive coincidences. Bateman et al. checked numerically that the first 20 ordinates have no nontrivial relations with coefficients in {−1,0,1}, which covers the distinct-element Sidon relations among those zeros. Best's computations bound m-independence of the first zeros (from the search summary; I didn't open the papers). So "NOT FOUND" applies only to the wording. It is not a new idea.
- **Search:** "linear independence hypothesis zeta zeros ordinates Sidon set γ1+γ2=γ3+γ4 additive relations".
- **Verdict:** Don't keep it. It's correct and the formal and English statements match, but it's a direct special case of the hypothesis and adds nothing.

Sources:
- [Linear relations of zeroes of the zeta-function (arXiv 1209.3843)](https://arxiv.org/pdf/1209.3843)
- [ar5iv version](https://ar5iv.labs.arxiv.org/html/1209.3843)
- [An effective Linear Independence conjecture (arXiv 2311.04860)](https://arxiv.org/pdf/2311.04860)
- [Martin, Toronto slides](https://personal.math.ubc.ca/~gerg/slides/Toronto-7Oct11.pdf)
- [Kowalski, large sieve & independence of zeros (arXiv 0807.2118)](https://arxiv.org/pdf/0807.2118)
