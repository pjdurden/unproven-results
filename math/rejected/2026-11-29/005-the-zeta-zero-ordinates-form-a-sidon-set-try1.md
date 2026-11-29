# The zeta zero ordinates form a Sidon set

- Hypothesis: #5 Linear independence of zeta zeros ([file](../../hypotheses/005-linear-independence-of-zeta-zeros.md), [Lean](../../formal/H005.lean))
- Date: 2026-11-29
- Status: REJECTED
- Lean: [005-the-zeta-zero-ordinates-form-a-sidon-set-try1.lean](005-the-zeta-zero-ordinates-form-a-sidon-set-try1.lean)

## Result
Take any positive ordinates a, b, c, d of nontrivial zeros of the Riemann zeta function. If a + b = c + d, then {a, b} = {c, d} as unordered pairs. So the ordinates form a Sidon set: each sum of two ordinates comes from only one pair. Two special cases follow (take a = b). No three distinct ordinates are in arithmetic progression. No ordinate is the average of two different ordinates.

## How it follows from the hypothesis
1. Let S be the set of ordinates and let v : S → ℝ be the inclusion. The hypothesis says v is linearly independent over ℚ. In the form used here, every finitely supported l : S →₀ ℚ with Σ l(γ)·γ = 0 is zero.
2. Given a + b = c + d, form l = (δ_a + δ_b) − (δ_c + δ_d), where δ_x is the indicator finsupp with value 1 at x. Its linear combination is (a + b) − (c + d) = 0. So l = 0, which means δ_a + δ_b = δ_c + δ_d as finitely supported functions S → ℚ.
3. Combinatorial lemma: in any type, δ_x + δ_y = δ_z + δ_w forces (x = z and y = w) or (x = w and y = z).
   - If x = z, cancelling δ_x gives δ_y = δ_w, so y = w.
   - If x = w, commute the right side, cancel, and get y = z.
   - Otherwise evaluate both sides at x. The left side is 1 + [y = x], which is at least 1. The right side is 0. This is a contradiction.
4. Apply the lemma to the subtype elements and project to ℝ to get the stated equalities.

## Why the hypothesis is needed
The statement is a strong arithmetic restriction on the ordinates: no relation γ₁ + γ₂ = γ₃ + γ₄ holds except the trivial ones. Nothing in Mathlib's theory of ζ rules out such a coincidence among its zeros. Ruling it out unconditionally is an open problem, since it would exclude, for example, three ordinates in arithmetic progression. The only input that removes all such relations is the absence of nontrivial ℚ-linear relations, which is exactly the hypothesis. A Sidon statement is weaker than full linear independence, but it is still not known to hold.

```lean
/-- Sidon property of the zeta zero ordinates: a sum of two ordinates determines
the unordered pair of summands. -/
def Result : Prop :=
  ∀ a b c d : ℝ, a ∈ zetaZeroOrdinates → b ∈ zetaZeroOrdinates →
    c ∈ zetaZeroOrdinates → d ∈ zetaZeroOrdinates →
    a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English says the same thing as `Result`: if a + b = c + d for positive ordinates, then {a, b} = {c, d}. The extra remarks follow from `Result` by setting a = b: no three distinct ordinates in arithmetic progression, and no ordinate is the average of two others. They don't add anything new. The Lean definition of the ordinate set (positive imaginary parts of zeros with 0 < Re s < 1) matches "positive ordinates of nontrivial zeros."
- **FROM_WILD: NO.** `Result` is just one case of the hypothesis. Linear independence over ℚ means no nontrivial rational relation holds among the ordinates. a + b − c − d = 0 is one such relation, with coefficients ±1 on four ordinates. The "proof" only plugs this one relation into the definition of linear independence. After that it's a small fact about finsupps with no number theory in it. Nothing about ζ is used beyond the hypothesis itself. The Sidon property is a known consequence of LI, and it's weaker. Deriving a weaker form of a conjecture from the conjecture is the "restatement or special case" situation, so this doesn't count as a result that rests on the wild part.
- **NOVELTY: KNOWN.** People in the field already know that LI rules out every additive relation of this kind, including three-term arithmetic progressions among ordinates. The literature lists "the ordinates don't lie in an arithmetic progression" as a weaker form of LI, and it studies unconditional partial results. Putnam showed there is no infinite arithmetic progression of zeros. Li and Radziwiłł showed that at least a third of the points in a vertical progression are not ordinates of zeros. Martin did related work for Dirichlet L-functions. I did one search. It found nothing that names the "Sidon" version as its own result. That doesn't make it new: it follows directly from the definition of LI.
- **Verdict:** Not worth keeping. It's correct but adds nothing beyond the hypothesis it came from.

Sources:
- [The Riemann-zeta function on vertical arithmetic progressions (arXiv:1208.2684)](https://arxiv.org/abs/1208.2684)
- [Martin, Toronto slides on LI and zeros of L-functions](https://personal.math.ubc.ca/~gerg/slides/Toronto-7Oct11.pdf)
- [Caltech resolver (published 2013)](https://resolver.caltech.edu/CaltechAUTHORS:20180614-113331440)
- [arXiv:2212.06520](https://arxiv.org/pdf/2212.06520)
