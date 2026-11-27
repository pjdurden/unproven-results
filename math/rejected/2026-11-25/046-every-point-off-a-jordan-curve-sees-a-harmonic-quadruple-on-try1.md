# Every point off a Jordan curve sees a harmonic quadruple on it as an inverted square, and distinct points use distinct quadruples

- Hypothesis: #46 Inscribed square conjecture ([file](../../hypotheses/046-inscribed-square-conjecture.md), [Lean](../../formal/H046.lean))
- Date: 2026-11-25
- Status: REJECTED
- Lean: [046-every-point-off-a-jordan-curve-sees-a-harmonic-quadruple-on-try1.lean](046-every-point-off-a-jordan-curve-sees-a-harmonic-quadruple-on-try1.lean)

## Result

Let J be a Jordan curve in the plane. One can assign to every point P not on J four points A, B, C, D of J such that:

- A, B, C, D are pairwise distinct.
- AB·PC = BC·PA, BC·PD = CD·PB, CD·PA = DA·PC, DA·PB = AB·PD, and AC·PB·PD = BD·PA·PC.
- (A-B)(C-D) + (B-C)(D-A) = 0 as complex numbers. This says the cross ratio is harmonic, so the four points lie on one circle or line.
- The assignment is injective. Even the three points A, B, D determine P.

So a claim giving one rigid figure on each curve yields, on every single curve, a family of harmonic quadruples indexed injectively by the whole complement of the curve. Each quadruple is balanced by the weights PA, PB, PC, PD.

## How it follows from the hypothesis

1. For P off J, the map z ↦ 1/(z-P) is continuous and injective on J, so the image of J is again a Jordan curve (`jordan_inv`). The hypothesis gives a square x, y, z, w on that image. Pull its vertices back to A, B, C, D on J.
2. The identity A - B = (y-x)(A-P)(B-P) (`diff`) writes all six differences of the four points in terms of one side of the square (`expand`).
3. Taking norms gives the five distance relations. Nonvanishing gives distinctness, and I² = -1 gives the harmonic relation (`forward`).
4. The same expansion gives (D-A)(B-P) = I(B-A)(D-P), which is affine in P (`lin`).
5. If P and Q share A, B, D, subtracting the two relations gives P = Q or D-A = I(B-A). In the second case (D-A)(B-D) = 0, contradicting distinctness. So the assignment is injective.

## Why the hypothesis is needed

The existence part is not weaker than the conjecture: `reverse` proves that Result implies Hypothesis. Given J, pick a point m off J and apply Result to the image of J under z ↦ 1/(z-m), at P = 0. The relations between sides together with the harmonic relation force the four preimages on J to be a square, in one of the two orientations (`core`, `backward`). Hence proving Result outright would prove the inscribed square conjecture for all Jordan curves.

```lean
/-- The four points `a, b, c, d` are pairwise distinct, harmonic (cross ratio condition), and
their sides and diagonals are balanced when weighted by the distances to `p`. -/
def Balanced (p a b c d : ℂ) : Prop :=
  (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ∧
  ‖a - b‖ * ‖c - p‖ = ‖b - c‖ * ‖a - p‖ ∧
  ‖b - c‖ * ‖d - p‖ = ‖c - d‖ * ‖b - p‖ ∧
  ‖c - d‖ * ‖a - p‖ = ‖d - a‖ * ‖c - p‖ ∧
  ‖d - a‖ * ‖b - p‖ = ‖a - b‖ * ‖d - p‖ ∧
  ‖a - c‖ * ‖b - p‖ * ‖d - p‖ = ‖b - d‖ * ‖a - p‖ * ‖c - p‖ ∧
  (a - b) * (c - d) + (b - c) * (d - a) = 0

/-- On every Jordan curve one can choose, for every point off the curve, a balanced harmonic
quadruple on the curve, in such a way that the quadruple determines the point. -/
def Result : Prop :=
  ∀ J : Set ℂ, IsJordanCurve J →
    ∃ A B C D : ℂ → ℂ,
      (∀ p : ℂ, p ∉ J →
        A p ∈ J ∧ B p ∈ J ∧ C p ∈ J ∧ D p ∈ J ∧ Balanced p (A p) (B p) (C p) (D p)) ∧
      (∀ p : ℂ, p ∉ J → ∀ q : ℂ, q ∉ J →
        A p = A q → B p = B q → D p = D q → p = q)
```

## Check report (separate AI call)
MATCH: YES

FROM_WILD: NO

NOVELTY: NOT FOUND

NOTES:

**MATCH**
- The body of the English claim agrees with `Result`. For each J there are functions A, B, C, D on the complement of J. They satisfy distinctness, five norm relations and the harmonic relation, and (A, B, D) determines p.
- "As an inverted square" in the headline is justified, because the Balanced relations characterise the preimage of a square under z ↦ 1/(z-p).
- "Distinct points use distinct quadruples" holds only for ordered (labelled) quadruples. The same unordered four points can serve both p and its reflection p* in their common circle, with the labelling reversed. `Result` does not exclude this. The headline should say "ordered".
- The injectivity is a property of one chosen assignment. The body says this, but the headline does not.

**FROM_WILD**
- `Result` is the hypothesis rewritten in Möbius coordinates. "Balanced at p" means exactly "the image under z ↦ 1/(z-p) is a nondegenerate square", with either orientation allowed.
- Jordan curves are closed under inversion at a point off the curve. The existence clause is therefore the hypothesis for the curve 1/(J-p), pulled back by routine algebra.
- The submission's own `reverse` gives `Result` → `Hypothesis` by the same change of variables. That shows the conjecture is really needed, but also that `Result` is the same statement conjugated. This is a restatement, which the rules require to be rejected.
- The "family indexed by the complement" comes from instantiating the universal quantifier over J at each 1/(J-p). Nothing relates the squares at different p: there is no continuity, coherence or counting.
- The injectivity clause does not use the conjecture. With a fixed orientation, (D-A)(B-p) = I(B-A)(D-p) is affine in p, so any labelled quadruple determines its point. It is an elementary fact about four points, with no dependence on Jordan curves or on an inscribed square existing. It adds no depth.
- For smooth, convex or locally monotone curves with p off the curve, applying known square peg theorems to the inverted curve gives the existence clause where that curve stays in a known class (smoothness does). The only open content is the original conjecture for rough curves, unchanged.

**NOVELTY**
- I ran three searches: inscribed square with inversion and harmonic quadrilaterals; square peg with cross ratio and Möbius invariance; and Möbius or conformal equivalent formulations (extended search).
- None returned this statement. I read search summaries only and did not open the papers. "Not found" reflects obscurity of phrasing rather than depth, since the argument is a one-step inversion.
- Nearest background returned:
  - [Inscribed square problem (Wikipedia)](https://en.wikipedia.org/wiki/Inscribed_square_problem)
  - [Matschke, A survey on the Square Peg Problem](https://www.math.u-bordeaux.fr/~bmatschke/SurveyOnSquarePeg06.pdf)
  - [Matschke, On the Square Peg Problem and Its Relatives](https://ar5iv.labs.arxiv.org/html/1001.0186)
  - [Matschke, Quadrilaterals inscribed in convex curves](https://ar5iv.arxiv.org/html/1801.01945), on circular quadrilaterals
  - [Square-like quadrilaterals inscribed in embedded space curves](https://arxiv.org/pdf/2103.13848)
  - [Inscribed Squares and Relation Avoiding Paths](https://arxiv.org/pdf/2301.01340)
  - [Tao, An integration approach to the Toeplitz square peg problem](https://terrytao.wordpress.com/2016/11/22/an-integration-approach-to-the-toeplitz-square-peg-problem/)

**Verdict:** not worth keeping.
