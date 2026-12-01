# Every Jordan curve contains uncountably many harmonic quadruples

- Hypothesis: #46 Inscribed square conjecture ([file](../../hypotheses/046-inscribed-square-conjecture.md), [Lean](../../formal/H046.lean))
- Date: 2026-11-30
- Status: PROVED IN LEAN from the hypothesis (no extra axioms); proof attempts without the hypothesis failed (evidence, not proof); not reviewed by a human; Lean rebuild passed at 9pm but the referee DISPUTES its meaning, origin or novelty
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

## 9pm verification (clean Lean rebuild + separate agent)
Clean rebuild, axiom gate and kernel replay passed.

Blind reading:
The file states two separate propositions, `Hypothesis` and `Result`, and proves neither. Here is what each definition says.

## `IsJordanCurve J`
A set `J ⊆ ℂ` is a Jordan curve if there is a map `γ` from Mathlib's `Circle` (the unit complex numbers {z : |z| = 1}, with the subspace topology) into ℂ such that:
- `γ` is continuous,
- `γ` is injective, and
- the image of `γ` is exactly `J`.

**Edge cases:**
- `Circle` is nonempty and compact, so `J` is a nonempty compact set homeomorphic to S¹. It is uncountable.
- The empty set, single points and arcs are excluded.
- There is no smoothness or rectifiability condition. Wild curves count, including curves of positive area (Osgood curves).
- Only the set `J` is constrained. The parametrization's orientation and starting point don't matter.

## `IsSquare4 a b c d`
This holds when `a ≠ b`, `d = a + i(b − a)` and `c = b + i(b − a)`.

With `v = b − a ≠ 0`, the points `a → b → c → d` go around a square of side `|v| > 0`, turning left at each corner (counterclockwise). The side vectors are `v, iv, −v, −iv`.
- The four points are automatically pairwise distinct.
- "Degenerate squares" are ruled out only by `a ≠ b`, and that is enough.
- The docstring's claim is correct: any non-degenerate square, with its vertices labelled counterclockwise from any starting vertex, satisfies this.

## `Hypothesis`
For every Jordan curve `J` there exist points `a, b, c, d`, all in `J`, that are the vertices of a square of positive size (in the order above).
- Only the four vertices must lie on `J`. Nothing is required of the sides or the interior.
- The labels are chosen existentially, so the counterclockwise requirement costs nothing.

This is exactly Toeplitz's inscribed square problem for arbitrary continuous Jordan curves. As far as I know it is still open in this generality; it is known for smooth and various regular curves. Here it is only defined as a `Prop`, not asserted.

## `IsHarmonic a b c d`
This holds when all six pairs among `a, b, c, d` are distinct and `(a−b)(c−d) + (a−d)(c−b) = 0`.
- The condition is written without division, so there are no division-by-zero junk values. Distinctness makes all the factors nonzero.
- Equivalently, `(a−b)(c−d) / ((a−d)(c−b)) = −1`. In the convention `(z₁,z₂;z₃,z₄) = (z₁−z₃)(z₂−z₄)/((z₁−z₄)(z₂−z₃))`, this is the cross-ratio `(a, c; b, d) = −1`.
- So the code fixes a pairing: `{a, c}` and `{b, d}` are the harmonic conjugate pairs. The docstring just says "cross-ratio −1" and doesn't say which pairing. The code does.

**Geometric meaning:**
- A real cross-ratio means the four points lie on one circle **or one line**.
- On a circle: `a, c` alternate with `b, d`, and `|a−b|·|c−d| = |a−d|·|b−c|` (a harmonic quadrilateral).
- On a line: one of `b, d` lies strictly between `a` and `c`, and the other lies outside. For example, `−1, ½, 1, 2`. Collinear quadruples are allowed.
- Square vertices in cyclic order are harmonic. Check with `1, i, −1, −i`: `2i + (−2i) = 0`. Most harmonic quadruples are not squares.

## `harmonicQuads J`
This is the set of **ordered** 4-tuples `(a, b, c, d) ∈ ℂ⁴` with all four entries in `J` and `IsHarmonic a b c d`.
- Each harmonic quadruple is counted with the 8 orderings that keep the pairing `{{a,c},{b,d}}`.
- That is a finite multiplicity, so it doesn't change whether the set is countable.

## `Result`
For every Jordan curve `J`, `harmonicQuads J` is not countable. In Mathlib, `Set.Countable` means "finite or countably infinite", so this says **uncountably many** ordered harmonic quadruples lie on `J`.

## Logical relationship
The names suggest `Result` is progress toward `Hypothesis`. Taken literally, it isn't.
- **`Result` does not imply `Hypothesis`.** It says nothing about squares. The quadruples can be any harmonic quadrilaterals on circles, or harmonic collinear quadruples.
- **`Hypothesis` does not imply `Result`.** An inscribed square gives one harmonic quadruple (8 ordered ones), not uncountably many.
- Both are just `def … : Prop`. The code proves neither. I haven't checked whether `Result` is true, and nothing here decides it.

Referee:
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**1. Match.** The English matches `Result`. It says the set of ordered harmonic quadruples on J is uncountable. Each 4-point set has at most 24 orderings, so uncountably many distinct 4-point subsets follows correctly. The identity (a−b)(c−d)+(a−d)(c−b) = 2(ac+bd) − (a+c)(b+d) is correct, so the stated "equivalently" form holds. One small point: "cross-ratio −1" in the English doesn't say which points are paired. The Lean fixes {a,c} and {b,d} as the conjugate pairs. That changes no meaning, because the English also gives the exact equation. The English also says "the result is strictly weaker than the hypothesis". The proof shows the hypothesis implies the result, and that the result doesn't imply the hypothesis. Nothing more is proved.

**2. From the wild part: answering NO because I'm unsure.** The proof really does use the hypothesis: it inverts at uncountably many centres p, applies the square-peg statement after each inversion, and bounds the bad centres with a finite-root argument. That is a clever proof, not a decorative one. But the question is whether the result's truth depends on the conjecture, and I doubt it does:

- **It is much less rigid than the square peg.** A harmonic quadruple is a single Möbius-invariant condition. Choose a, c on J and let σ be the Möbius involution that fixes a and c. You then need one b ∈ J with σ(b) ∈ J. That is 3 parameters and 1 condition, so you'd expect a 2-dimensional family of solutions. Squares are 0-dimensional (finitely many expected).
- **Collinear quadruples also count,** which weakens the requirement further.
- **The conclusion is mild.** "Uncountable" is far less than a 2-dimensional family. A topological or intersection argument for J ∩ σ_{a,c}(J), varying over (a,c), very plausibly proves it without square peg.

So the result likely holds unconditionally, and the hypothesis is probably a large hammer for a soft fact. I didn't find or finish an unconditional proof in the time available. That doubt is why I answered NO.

**3. Novelty.** I found no statement of "every Jordan curve inscribes (uncountably many) harmonic quadruples". Related work:

- Makeev's conjecture says every cyclic quadrilateral inscribes in every Jordan curve. A harmonic quadrilateral is cyclic, so this would cover it.
- Greene–Lobb proved that conjecture for smooth Jordan curves, and Akopyan–Avvakumov proved it for convex C¹ curves. Either gives the result for those curves: there are uncountably many harmonic shapes up to similarity, and each one inscribes.
- For rough curves it is open as stated (Pak's question about trapezoids is still open there). That partly helps the result's case for novelty, but the collinear case and the low rigidity still make an elementary proof likely.

Searches run: "every Jordan curve inscribes harmonic quadrilateral cross-ratio -1"; "Makeev conjecture cyclic quadrilateral inscribed every Jordan curve Möbius …".

Sources:
- [Akopyan–Avvakumov, Any cyclic quadrilateral can be inscribed in any closed convex smooth curve](https://arxiv.org/pdf/1712.10205)
- [Greene–Lobb, Cyclic quadrilaterals and smooth Jordan curves](https://arxiv.org/pdf/2011.05216)
- [Polygons inscribed in Jordan curves with prescribed edge ratios](https://arxiv.org/pdf/2211.05515)
- [Harmonic quadrilateral (Wikipedia)](https://en.wikipedia.org/wiki/Harmonic_quadrilateral)
- [Inscribed square problem (Wikipedia)](https://www.wikipedia.org/wiki/Toeplitz%27_conjecture)
- [Quadrilaterals inscribed in convex curves](https://ar5iv.arxiv.org/html/1801.01945)
