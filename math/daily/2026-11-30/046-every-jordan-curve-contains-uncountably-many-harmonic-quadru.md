# Every Jordan curve contains uncountably many harmonic quadruples

- Hypothesis: #46 Inscribed square conjecture ([file](../../hypotheses/046-inscribed-square-conjecture.md), [Lean](../../formal/H046.lean))
- Date: 2026-11-30
- Status: PROVED IN LEAN from the hypothesis (no extra axioms); proof attempts without the hypothesis failed (evidence, not proof); not reviewed by a human
- Lean: [046-every-jordan-curve-contains-uncountably-many-harmonic-quadru.lean](046-every-jordan-curve-contains-uncountably-many-harmonic-quadru.lean)

## Result
Four points a, b, c, d of the plane form a **harmonic quadruple** when they are pairwise distinct and their cross-ratio is -1:

(a - b)(c - d) + (a - d)(c - b) = 0.

Equivalently, (a+c)(b+d) = 2(ac+bd). Such points lie on one circle or one line, and |a-b||c-d| = |a-d||c-b|. Every nondegenerate square is harmonic, and so is every Möbius image of a square.

**Claim.** For every Jordan curve J in the plane, the set of ordered quadruples (a, b, c, d) in J⁴ that are harmonic is uncountable. A single 4-point set gives at most 24 orderings, so J also contains uncountably many distinct 4-point harmonic subsets.

## How it follows from the hypothesis
1. J is compact because it is the continuous image of the circle. So the real parts of its points are bounded above by some R, and every real t > R lies off J.
2. For distinct a, b, c, d set Q(p) = (b-p)(d-p)((a-p)+(c-p)) - (a-p)(c-p)((b-p)+(d-p)). This equals α p² + β p + γ with α = (b+d)-(a+c) and β = 2(ac-bd). Suppose Q had three distinct roots. Taking differences of the root equations forces α = 0 and then β = 0. Then (b-a)(b-c) = bα + β/2 = 0, which contradicts a ≠ b and b ≠ c. So for each quadruple only finitely many p satisfy Q(p) = 0.
3. Suppose the harmonic quadruples in J were countable. Then the union B of their finite root sets would be countable. A countable set of reals has Lebesgue measure zero, but (R, ∞) has infinite measure. So some real t > R has p = t outside B, and p is off J by step 1.
4. The map z ↦ (z-p)⁻¹ is continuous and injective on J, so it sends J to a Jordan curve. The hypothesis gives a, b, c, d in J such that A = (a-p)⁻¹, B = (b-p)⁻¹, C = (c-p)⁻¹, D = (d-p)⁻¹ form a nondegenerate square.
5. A square's vertices are pairwise distinct, so a, b, c, d are too. With u = B - A we have (B-A)(D-C) + (D-A)(B-C) = u(-u) + (iu)(-iu) = 0. Using x⁻¹ - y⁻¹ = (y-x)x⁻¹y⁻¹, the cross-ratio expression of the points (a-p) = A⁻¹, and so on, is this quantity times A⁻¹B⁻¹C⁻¹D⁻¹. Hence (a, b, c, d) is a harmonic quadruple in J.
6. A square is a parallelogram, so A + C = B + D. Clearing denominators gives Q(p) = 0 for this quadruple, so p is in B. This contradicts step 3.

## Why the hypothesis is needed
The squares in a Jordan curve are themselves harmonic, but the hypothesis promises only one of them. The proof gets uncountably many harmonic quadruples by applying the hypothesis after an inversion at each of uncountably many centres p. Each harmonic quadruple can arise from only finitely many centres, which is the algebra of step 2. Without the inscribed-square statement there is no known way to find even one harmonic quadruple on an arbitrary rough Jordan curve, let alone uncountably many. The result is strictly weaker than the hypothesis: it says nothing about squares in J itself.

```lean
/-- Four pairwise distinct points with cross-ratio `-1` (a harmonic quadruple). -/
def IsHarmonic (a b c d : ℂ) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    (a - b) * (c - d) + (a - d) * (c - b) = 0

/-- Ordered harmonic quadruples with all four points on `J`. -/
def harmonicQuads (J : Set ℂ) : Set (ℂ × ℂ × ℂ × ℂ) :=
  {q | q.1 ∈ J ∧ q.2.1 ∈ J ∧ q.2.2.1 ∈ J ∧ q.2.2.2 ∈ J ∧
    IsHarmonic q.1 q.2.1 q.2.2.1 q.2.2.2}

/-- Every Jordan curve contains uncountably many harmonic quadruples. -/
def Result : Prop :=
  ∀ J : Set ℂ, IsJordanCurve J → ¬ (harmonicQuads J).Countable
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: NOT FOUND
NOTES:
- **Match.** `Result` says that for every Jordan curve J, the set of ordered quadruples in J⁴ that are pairwise distinct and satisfy (a−b)(c−d) + (a−d)(c−b) = 0 is not countable. That is exactly the cross-ratio −1 condition. The English adds that J has uncountably many distinct 4-point harmonic subsets. That extra sentence is not in `Result`, but it follows at once (at most 24 orderings per set), so I don't count it as claiming more. The remarks about concyclicity and Möbius images of squares are background, not part of the claim. The wording "harmonic quadruple" is faithful.
- **From wild.** The hypothesis does real work. It is applied to the inverted curve 1/(J−p) for uncountably many centres p. A fixed quadruple can come from only finitely many centres (the quadratic Q(p)). Putting these together forces uncountably many quadruples. The hypothesis is not used decoratively, and `Result` is not a special case or a restatement: it says nothing about squares on J itself.
  - **Is `Result` already known?** I found no theorem saying every continuous Jordan curve contains even one harmonic (cross-ratio −1, concyclic) quadruple. Here is the relevant literature:
    - Makeev's conjecture, that every cyclic quadrilateral can be inscribed in every Jordan curve, is proved only for convex C¹ curves (Akopyan–Avvakumov) and smooth curves (Greene–Lobb).
    - For every cyclic quadrilateral that is not an isosceles trapezoid, some non-smooth Jordan curve fails to inscribe it.
    - Non-square harmonic isosceles trapezoids exist (sides 1 and 4, legs 2). Inscribing isosceles trapezoids in arbitrary continuous curves is still open; the 2026 Floer-homology paper only covers smooth curves and some non-smooth cases.
    - Vaughan's rectangle theorem doesn't help: a harmonic rectangle must be a square.
  - **Risk:** the harmonic family is Möbius-invariant and two-parameter, so it is much more flexible than squares. I tried a direct proof. It reduces to showing that J meets its image under the involution σ_{a,c} (the Möbius map fixing a and c with multiplier −1) somewhere other than a and c, for some pair a, c in J. A first attempt with ordering in the universal cover plus swapping a and c almost works. It fails on the same shrinking degeneration that blocks the square peg problem (b and d collapsing onto a or c). So an elementary unconditional proof may exist, but I couldn't build one and found none published. That is the main reason someone could reject this result.
- **Worth keeping?** Weakly yes. It is a real, non-trivial consequence of the conjecture, and its unconditional status is apparently open. Its value depends on nobody finding a cheap direct proof of the harmonic version.
- **Searches:** "every Jordan curve inscribes harmonic quadrilateral cross-ratio -1"; "Jordan curve inscribed quadrilateral Möbius image of a square"; "Jordan curve inscribed four points cross-ratio conformal square peg Möbius invariant" (extended). None turned up the statement.

Sources:
- [Akopyan–Avvakumov, any cyclic quadrilateral in convex smooth curves (arXiv 1712.10205)](https://arxiv.org/pdf/1712.10205)
- [Matschke, Quadrilaterals inscribed in convex curves (1801.01945)](https://ar5iv.arxiv.org/html/1801.01945)
- [Inscriptions of Isosceles Trapezoids in Jordan Curves (2604.27717)](https://arxiv.org/abs/2604.27717)
- [Greene–Lobb related (2011.05216)](https://arxiv.org/abs/2011.05216v1)
- [Matschke survey on the Square Peg Problem](https://www.ams.org/notices/201404/rnoti-p346.pdf)
- [The Rectifiable Rectangular Peg Problem (2412.21057)](https://arxiv.org/pdf/2412.21057)
- [Harmonic quadrangle (Pamfilos)](https://users.math.uoc.gr/~pamfilos/eGallery/problems/HarmonicQuad.html)
- [Variants of the square peg problem (UB thesis)](https://diposit.ub.edu/dspace/bitstream/2445/202745/1/tfg_berlinches_planas_oriol.pdf)
- [Inscribed square problem (Wikipedia)](https://en.wikipedia.org/wiki/Inscribed_square_problem)
