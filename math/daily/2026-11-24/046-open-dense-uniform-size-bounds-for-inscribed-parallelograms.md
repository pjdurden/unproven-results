# Open-dense uniform size bounds for inscribed parallelograms of all affine shapes

- Hypothesis: #46 Inscribed square conjecture ([file](../../hypotheses/046-inscribed-square-conjecture.md))
- Date: 2026-11-24
- Status: NOT LEAN-PROVEN (prose only, AI-checked before Lean was required); not reviewed by a human
- Novelty: no prior work found in one AI web search, which does not prove it is new

## Hypothesis assumed

Every Jordan curve C in R² (the image of an injective continuous map S¹ → R²) contains the four vertices of a nondegenerate square, that is, one of positive side length. No regularity of C is assumed.

## Result

**Notation.** Let 𝓗 be the set of real symmetric positive definite 2×2 matrices of determinant 1. It is one sheet of a hyperboloid, a closed smooth surface in the 3-dimensional space of symmetric matrices. For Q in 𝓗, a *Q-square* is a nondegenerate parallelogram with side vectors u, v satisfying uᵀQv = 0 and uᵀQu = vᵀQv. Thus I-squares are ordinary squares.

For a Jordan curve C, let P(C) ⊂ C⁴ ⊂ R⁸ be the set of (a,b,c,d) in C⁴ with a + c = b + d and det(b−a, d−a) > 0. These are the positively oriented, labelled inscribed parallelograms. The area is A = det(b−a, d−a).

**Theorem.** Assume the hypothesis. Let C be any Jordan curve.

1. Every (a,b,c,d) in P(C) is a Q-square for exactly one Q in 𝓗, and the resulting shape map S: P(C) → 𝓗 is continuous and surjective.
2. There is an open dense set G ⊂ 𝓗 such that every Q₀ in G has a neighbourhood U and a number ε > 0 for which, for **every** Q in U, C contains the vertices of a Q-square of area at least ε.
3. For some ε > 0, the compact set of members of P(C) with area at least ε has positive 2-dimensional Hausdorff measure. In particular dim_H P(C) ≥ 2. The bound 2 is attained when C is a circle.

## Why it matters

The hypothesis yields one square per curve and gives no control on its size. Approximating a rough curve by smooth ones famously fails because the squares may shrink to points. Part 2 says that, for a fixed curve however rough, this shrinking can be excluded locally uniformly for an open dense set of affine shapes. Part 3 turns a bare existence statement into a 2-dimensional family, with the best possible dimension bound valid for all Jordan curves.

## Logic

1. **The shape is unique and smooth.** Given (a,b,c,d) in P(C), let M be the matrix with columns u = b−a and v = d−a, so det M = A > 0. The parallelogram is a Q-square exactly when MᵀQM = λI for some λ > 0. If det Q = 1, taking determinants gives λ² = A², so λ = A. Hence Q must equal
 S(a,b,c,d) = (det M) M⁻ᵀM⁻¹.
 Conversely, this matrix is symmetric positive definite, has determinant A²·A⁻² = 1, and satisfies MᵀQM = A·I. So exactly one Q works. The formula is smooth in M on {det M > 0}, so S is continuous, and it extends smoothly to an open neighbourhood of P(C) in R⁸ by the same formula in a, b, d.

2. **Surjectivity.** Fix Q in 𝓗 and let T = Q^{1/2}, an invertible linear map with TᵀT = Q. Since T is a homeomorphism of the plane, T(C) is a Jordan curve. By the hypothesis it contains the vertices of a nondegenerate square. Apply T⁻¹: C contains the vertices of a nondegenerate parallelogram. If its side vectors are u, v, then Tu and Tv are orthogonal and of equal length, so uᵀQv = 0 and uᵀQu = vᵀQv. It is therefore a Q-square. Labelling its vertices cyclically in positive orientation gives a point of P(C) with shape Q. This proves part 1.

3. **Exhaustion by compact sets.** For n ≥ 1 let Kₙ be the set of points of P(C) with area at least 1/n. It is the subset of the compact set C⁴ given by the closed conditions a + c = b + d and det(b−a, d−a) ≥ 1/n, so it is compact. Clearly P(C) is the union of the Kₙ.

4. **Closed sets of shapes.** Let Wₙ = S(Kₙ). By continuity Wₙ is compact, hence closed in 𝓗. By step 2, the union of all Wₙ is 𝓗.

5. **Baire argument.** 𝓗 is a closed subset of a finite-dimensional space, so it is a complete metric space. Every nonempty open V ⊂ 𝓗 is also a Baire space, and V is the union of the relatively closed sets Wₙ ∩ V. So some Wₙ ∩ V has nonempty interior in V, hence in 𝓗. Therefore G, the union over n of int(Wₙ), meets every nonempty open V, and G is open and dense.

6. **Part 2.** If Q₀ is in G, choose n with Q₀ in U := int(Wₙ) and put ε = 1/n. Every Q in U is S(p) for some p in Kₙ. This p is an inscribed Q-square of area at least ε.

7. **Positive measure.** Since 𝓗 is nonempty, G is nonempty, so some Wₙ contains a nonempty open subset of the smooth surface 𝓗. Hence H²(Wₙ) > 0. The map S is smooth near the compact set Kₙ, hence locally Lipschitz there, and a locally Lipschitz map on a compact metric space is Lipschitz. If L > 0 is a Lipschitz constant for S on Kₙ, then 0 < H²(Wₙ) ≤ L² H²(Kₙ). So H²(Kₙ) > 0 and dim_H P(C) ≥ 2.

8. **Sharpness.** Let C be a circle with center o. In an inscribed parallelogram with distinct vertices, opposite angles are equal and also sum to π, so all angles are right angles. Each diagonal is then a diameter, so c = 2o − a and d = 2o − b. Hence P(C) lies in the image of the smooth map (a,b) ↦ (a, b, 2o−a, 2o−b) on the 2-dimensional torus C × C, so dim_H P(C) ≤ 2. With step 7, equality holds. ∎

## Where the hypothesis is used

Only in step 2, where it is applied to the whole two-parameter family of Jordan curves Q^{1/2}(C), Q in 𝓗. Surjectivity of S is what makes the Baire argument in step 5 produce a dense G. Conversely, surjectivity for every C contains the hypothesis itself (take Q = I), so this argument cannot dispense with it.

## Extra inputs

- Baire category theorem for complete metric spaces, including its consequence for nonempty open subsets (standard). Its hypotheses are checked in steps 4 and 5.
- Every positive definite symmetric matrix has a positive definite symmetric square root (standard).
- Lipschitz maps with constant L increase H² by at most the factor L² (standard). A locally Lipschitz map on a compact metric space is Lipschitz (standard). Compactness and smoothness are checked in steps 3 and 1.
- A nonempty open subset of a smooth embedded surface has positive H² measure (standard).
- Opposite angles of a convex quadrilateral inscribed in a circle sum to π (standard).
- No further unproved assumptions.

## Weakest step

Step 5 is logically complete but nonconstructive. It gives no explicit ε or open set U, and it does not show that G is all of 𝓗. In particular, it does not show that Q = I lies in G, so no bound is claimed for shapes near the ordinary square. Separately, novelty is not certified: I have not seen this statement, but I did not search the literature. The dimension bound in part 3 might also be obtainable unconditionally from known results on inscribed rhombi, and I do not claim otherwise.

## Check report (separate AI call)
VERDICT: VALID

NOVELTY: NOT FOUND

NOTES:

**Step checks**
1. **Shape map: correct.** From MᵀQM = λI with det Q = 1, we get λ² = A², so λ = A. Then Q = A·M⁻ᵀM⁻¹ is forced, and the converse checks. The formula is smooth on {det M > 0}, which is open in R⁸.
2. **Surjectivity: correct.** T = Q^{1/2} is a linear homeomorphism, so T(C) is a Jordan curve and the hypothesis applies as stated. No regularity or size control is added. Pulling back preserves the parallelogram relation and nondegeneracy. Cyclic relabelling gives positive orientation and does not change Q, since the Q-square condition is symmetric under swapping u and v and changing signs.
3. **Kₙ compact: correct.** It is cut out of C⁴ by closed conditions. The case Kₙ = ∅ is harmless. The Kₙ cover P(C).
4. **Wₙ compact: correct.** They cover 𝓗 by step 2.
5. **Baire: correct.** 𝓗 is closed in R³, since det = 1 prevents a limit from being singular. It is therefore complete, and open subsets of it are Baire. The interior of Wₙ ∩ V in V is open in 𝓗 and lies in int(Wₙ) ∩ V, so G is dense.
6. **Part 2: correct.** The bound ε = 1/n holds for every Q in int(Wₙ), and the area is the Euclidean area throughout.
7. **Positive measure: correct.** S is smooth on a neighbourhood of Kₙ, so it is locally Lipschitz on a compact set and hence Lipschitz there. H²(Wₙ) > 0 and H²(Wₙ) ≤ L²H²(Kₙ) give H²(Kₙ) > 0, even if H²(Kₙ) is infinite.
8. **Circle: correct.** An inscribed nondegenerate parallelogram is convex and its vertices are in cyclic order, so it is a rectangle and its diagonals are diameters. P(C) then lies in a Lipschitz image of a 2-torus, so its dimension is at most 2. Step 7 gives equality.

**Cited tools.** Baire category, the positive definite square root, Hausdorff measure under Lipschitz maps, positive H² on open pieces of a surface, and opposite angles of a cyclic quadrilateral are all standard. Their hypotheses hold here.

**Use of the hypothesis and triviality**
- The hypothesis is used only in step 2, for the curves Q^{1/2}(C), and is not strengthened. It is needed for the surjectivity in part 1, since Q = I recovers it.
- Part 2 does not just restate the hypothesis. It is, however, a short and soft argument: affine invariance plus Baire.

**Reservations that do not affect correctness**
- Part 3 appears to be obtainable unconditionally. The known theorem says every Jordan curve has an inscribed rhombus with two sides parallel to any given line. Applied to all Q^{1/2}(C), it gives a 3-parameter family of (Q, line) data. Each parallelogram accounts for only a 1-parameter family of Q, since it must satisfy |u|_Q = |v|_Q. The same Baire and Hausdorff argument should then give H² > 0. The submission explicitly says part 3 may be unconditional and does not claim otherwise. The implication as stated stays true, but the conditional content is mainly surjectivity and part 2.
- The "Why it matters" wording about excluding "this shrinking" is loose. Part 2 controls squares as the shape Q varies for a fixed C. It does not control squares along smooth approximations of C, and it says nothing about Q = I. The theorem does not claim more.

**Searches.** I ran four web searches:
- inscribed parallelograms, affine squares, Baire category and open dense sets of shapes
- Hausdorff dimension of the space of inscribed parallelograms or rectangles
- rhombi with sides parallel to a line (Nielsen), Vaughan, and measure
- affine or two-parameter families (Makeev, Karasev, Hugelmeyer, Schwartz)

None returned this statement. I worked from search summaries and did not read the papers in full, so NOT FOUND means only that these searches did not find it.

**Closest prior work**
- Fung, "Every Jordan curve inscribes uncountably many rhombi". No regularity is assumed, and it gives an open interval of angles: https://arxiv.org/abs/2010.05101v1 and https://doi.org/10.1007/s10711-021-00659-2
- Inscribed rhombi with two sides parallel to any given line, any simple closed curve: https://www.webpages.uidaho.edu/~markn/squares/thmB.html
- Inscribed rectangles in a smooth Jordan curve attain at least one third of all aspect ratios: https://arxiv.org/abs/1911.07336
- Matschke, square peg survey and relatives (open dense classes of curves, not of shapes): https://www.math.u-bordeaux.fr/~bmatschke/SurveyOnSquarePeg_extension14.pdf and https://ar5iv.labs.arxiv.org/html/1001.0186
- Hugelmeyer, "Inscribed Squares and Relation Avoiding Paths": https://arxiv.org/abs/2301.01340v1
- Akopyan–Avvakumov, cyclic quadrilaterals in convex C¹ curves: https://ar5iv.arxiv.org/html/1712.10205
- Karasev, "A note on Makeev's conjectures": https://arxiv.org/pdf/1002.4070
- Background: https://en.wikipedia.org/wiki/Inscribed_square_problem

## 9pm verification (separate agent)
VERDICT: VALID
NOVELTY: NOT FOUND
NOTES:

**Independent derivation.** A parallelogram inscribed in C is a Q-square exactly when its image under Q^{1/2} is a square inscribed in Q^{1/2}(C). Applying the hypothesis to each Q^{1/2}(C) makes the shape map surjective. P(C) is σ-compact via area superlevel sets, so Baire on the 2-manifold 𝓗 gives an open dense union of interiors. A Lipschitz image then gives the measure bound. This is the route the proof takes, and I found no gap.

**Step-by-step check**
1. *Shape is unique and smooth.* Holds.
   - For M = [u v], the condition is MᵀQM = λI, with λ = uᵀQu > 0. So Q = λM⁻ᵀM⁻¹.
   - det Q = 1 gives λ² = A², hence λ = A because A > 0.
   - Conversely, A·M⁻ᵀM⁻¹ is symmetric positive definite with determinant 1. It is smooth where det M > 0, which is an open subset of R⁸.
2. *Surjectivity.* Holds.
   - T(C) is a Jordan curve with no regularity needed, so the hypothesis applies as stated and is not strengthened.
   - T⁻¹ preserves parallelograms and nondegeneracy, and |Tu|² = uᵀQu. Positive cyclic labelling gives det > 0.
   - The hypothesis's "square" is read as nondegenerate. This is the standard meaning; otherwise the conjecture is trivial.
3. *Compactness.* Holds. Kₙ is a closed subset of the compact set C⁴, and ∪Kₙ = P(C). Empty Kₙ cause no trouble.
4. *Wₙ closed.* Holds. Wₙ is a continuous image of a compact set, and ∪Wₙ = 𝓗 by step 2.
5. *Baire.* Holds. 𝓗 is closed in the symmetric matrices (det = 1, positive trace), hence complete. Nonempty open subsets are Baire. An interior relative to an open V is an interior in 𝓗. So G is open and dense.
6. *Part 2.* Holds. U = int(Wₙ) and ε = 1/n work, and the quantifier order (one ε for all Q in U) is correct.
7. *Positive measure.* Holds. S is C¹ on an open neighbourhood of Kₙ, so it is Lipschitz on small balls, and compactness gives a global Lipschitz constant on Kₙ. A nonempty relatively open subset of a smooth surface has H² > 0. So H²(Kₙ) > 0, with ε = 1/n, and dim_H P(C) ≥ 2. Only H² > 0 is claimed, not finiteness.
8. *Sharpness.* Holds. det > 0 gives a nondegenerate convex cyclic quadrilateral. Its opposite angles are equal and supplementary, so it is a rectangle, and its diagonals are diameters. P(C) lies in a smooth image of a 2-torus, so dim_H ≤ 2.

**Edge cases and counterexample attempts**
- *Circle.* Inscribed rectangles with side ratio t and rotation angle φ, taken with their cyclic labellings, realise every positive definite determinant-1 shape. S is onto, consistent with part 1. As Q tends to infinity in 𝓗 the area tends to 0. This does not conflict with part 2, which is only local.
- *Part 2.* It would fail only if S were not onto, which would require a counterexample to the hypothesis.
- *Limits stated in the proof.* It correctly does not claim that I lies in G. The statement that surjectivity implies the hypothesis (take Q = I) is correct.
- *Cited theorems.* Baire, the positive square root, Lipschitz behaviour of H², locally Lipschitz on a compact metric space implying Lipschitz, and the cyclic quadrilateral theorem are all textbook results. I checked their hypotheses from knowledge and did not look them up.

**Literature search.** I ran three web searches and read only result summaries, not full papers. They covered:
- inscribed parallelograms of all affine shapes with Baire or open-dense arguments;
- Hausdorff dimension of spaces of inscribed parallelograms or rhombi for arbitrary Jordan curves;
- measure or area bounds for inscribed rectangles.

I found no statement of this theorem. Related work:
- [Fung, uncountably many inscribed rhombi](https://ar5iv.labs.arxiv.org/html/2010.05101): unconditional, with no dimension claim reported.
- [Survey material attributing a result to Nielsen](https://users.renyi.hu/~makai/sibiu.pdf): every Jordan curve is reported to inscribe a parallelogram with a prescribed side direction and side ratio. This is a two-parameter unconditional family, so it may yield the dimension bound in part 3 without the hypothesis. The proof already allows for that. It does not give part 1 or part 2.
- [Matschke](https://pdf.arxiv.org/pdf/1001.0186): open and dense classes of curves, not of shapes.
- [Schwartz, trichotomy for inscribed rectangles](https://ar5iv.labs.arxiv.org/html/1804.00740).
- [Hugelmeyer, aspect ratios for smooth curves](https://arxiv.org/pdf/1911.07336).
- [Rectifiable rectangular peg problem](https://arxiv.org/pdf/2412.21057).
- [Survey noting manifold structure of inscribed rectangles for generic smooth curves](https://arxiv.org/html/2604.17116).

The affine reduction and Baire exhaustion are each routine, so "NOT FOUND" means only that this search found no prior statement.
