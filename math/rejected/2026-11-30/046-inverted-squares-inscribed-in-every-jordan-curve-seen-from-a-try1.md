# Inverted squares inscribed in every Jordan curve, seen from any point off the curve

- Hypothesis: #46 Inscribed square conjecture ([file](../../hypotheses/046-inscribed-square-conjecture.md), [Lean](../../formal/H046.lean))
- Date: 2026-11-30
- Status: REJECTED
- Lean: [046-inverted-squares-inscribed-in-every-jordan-curve-seen-from-a-try1.lean](046-inverted-squares-inscribed-in-every-jordan-curve-seen-from-a-try1.lean)

## Result
Let J be a Jordan curve in the plane and let p be any point not on J (inside or outside). Then J contains four points a, b, c, d whose images under the inversion-type map z ↦ 1/(z − p) are the vertices of a nondegenerate square, in counterclockwise order.

Equivalently, J contains four concyclic points that come from a square under a Möbius transformation sending p to infinity. As p varies, this gives one such configuration for every point of the plane off the curve. The Lean file also proves the converse, so the Result is equivalent to the hypothesis.

## How it follows from the hypothesis
1. Let f(z) = (z − p)⁻¹. Since p ∉ J, the map z ↦ z − p is never zero on J. If γ parametrizes J, then f ∘ γ is continuous.
2. f is injective on all of ℂ, because inversion and translation are both injective. So f ∘ γ is injective.
3. The range of f ∘ γ is f(J). So f(J) is a Jordan curve (lemma `jordan_inv`).
4. Apply the inscribed square hypothesis to f(J). It gives vertices f(a), f(b), f(c), f(d) of a square, with a, b, c, d ∈ J. These are the required points.

Converse (`reverse`): J is compact and ℂ is not, so there is a point q ∉ J. Apply the Result to the Jordan curve K = {(z − q)⁻¹ : z ∈ J} with the point 0. The point 0 is not on K, since an inverse is never zero. This gives a square with vertices a − q, b − q, c − q, d − q, where a, b, c, d ∈ J. Translating by q gives a square on J.

## Why the hypothesis is needed
Inversion turns a Jordan curve into a completely different Jordan curve. Squares on that new curve correspond to circle-and-cross-ratio configurations on the original curve, not to squares. Nothing about the original curve's geometry produces these configurations directly. The converse shows the Result for all J and p is equivalent to the inscribed square conjecture. So proving the Result outright would settle Toeplitz's open problem.

```lean
/-- For every Jordan curve `J` and every point `p` off `J`, the curve contains four points
whose images under `z ↦ (z - p)⁻¹` form a nondegenerate square. -/
def Result : Prop :=
  ∀ J : Set ℂ, IsJordanCurve J → ∀ p : ℂ, p ∉ J →
    ∃ a ∈ J, ∃ b ∈ J, ∃ c ∈ J, ∃ d ∈ J,
      IsSquare4 (a - p)⁻¹ (b - p)⁻¹ (c - p)⁻¹ (d - p)⁻¹
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**Verdict: not worth keeping.** The Result is the inscribed square conjecture applied to a relabelled curve.

**MATCH (NO).** The core sentence of the English claim matches the Lean `Result`: for every Jordan curve J and every p ∉ J, there are a, b, c, d ∈ J whose images (z−p)⁻¹ form a nondegenerate counterclockwise square. Two parts of the English say more than that:
- **"Concyclic" is wrong in a corner case.** The four image points lie on the square's circumcircle. If that circle passes through 0, then under z ↦ p + 1/w the points a, b, c, d come out collinear, not concyclic. So they are only concyclic in the generalized sense, where a line counts as a circle.
- **The converse isn't part of `Result`.** "The Lean file also proves the converse" refers to a separate lemma (`reverse`). I was told not to check steps, so I haven't verified it.

Since I'm told to answer NO when unsure, this is NO.

**FROM_WILD (NO).** The proof only does two things. First, it shows that f(z) = (z−p)⁻¹ sends J to another Jordan curve f(J); this is routine, since f is continuous and injective away from p. Second, it applies the Hypothesis once, to f(J). That is a trivial use of the hypothesis on one transformed curve, and the claimed converse would make the Result simply equivalent to the Hypothesis. A restatement does not count, so this is NO.

**NOVELTY (NOT FOUND).** I searched for "inscribed square problem inversion Möbius transformation Jordan curve equivalent formulation". Nothing states this inversion form. The results cover the standard problem, a configuration-space reformulation, and partial results (Emch 1916, Stromquist, Chambers 2022). The only "Möbius" hit is the Möbius strip that comes up as a configuration space, not a Möbius transformation. "Not found" here says nothing about value: no one would publish this because it is a direct relabelling of the conjecture.

Sources:
- [Inscribed square problem – Wikipedia](https://en.wikipedia.org/wiki/Inscribed_square_problem)
- [Toeplitz' conjecture – Wikipedia](https://www.wikipedia.org/wiki/Toeplitz%27_conjecture)
- [squares on curves (Stanford blog)](https://web.stanford.edu/~dkim04/blog/squares-on-curves)
- [Inscribed Square Problem – Open Problem Garden](https://garden.irmacs.sfu.ca/op/inscribed_square_problem)
- [Inscribed Squares and Relation Avoiding Paths (arXiv 2301.01340)](https://arxiv.org/pdf/2301.01340)
- [arXiv 2301.01340v1](https://arxiv.org/abs/2301.01340v1)
- [On the square peg problem (arXiv 2203.02613)](https://ar5iv.labs.arxiv.org/html/2203.02613)
- [arXiv 1001.0186](https://pdf.arxiv.org/pdf/1001.0186)
- [rnoti-p346 (Scribd)](https://www.scribd.com/document/689298400/rnoti-p346)
- [Inscribed square problem – Wikiwand](https://wikiwand.com/en/Inscribed_square_problem)
