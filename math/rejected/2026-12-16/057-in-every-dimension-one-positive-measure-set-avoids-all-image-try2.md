# In every dimension, one positive-measure set avoids all images of finitely many infinite patterns under nonlinear triangular maps, in every coordinate order

- Hypothesis: #57 Erdos similarity conjecture ([file](../../hypotheses/057-erdos-similarity-conjecture.md), [Lean](../../formal/H057.lean))
- Date: 2026-12-16
- Status: REJECTED
- Lean: [057-in-every-dimension-one-positive-measure-set-avoids-all-image-try2.lean](057-in-every-dimension-one-positive-measure-set-avoids-all-image-try2.lean)

## Result

Call a map T from ℝ^d to ℝ^d *triangular* if, for some ordering σ of the input coordinates and some ordering τ of the output coordinates,

T(p)_{τ(i)} = g_i(p) + c_i(p) · p_{σ(i)}, with c_i never zero,

where g_i and c_i depend only on the earlier coordinates p_{σ(j)}, j < i. Apart from this, g_i and c_i are completely arbitrary. They need not be continuous or even measurable.

**Claim.** Let A_1, ..., A_m be infinite subsets of ℝ^d. Then there is a single measurable set E in ℝ^d of positive measure such that E contains no T(A_k), for any k and any triangular T in any of the coordinate orders.

The class of maps is infinite-dimensional. It includes:
- translations composed with invertible diagonal, triangular or coordinate-permuting matrices
- shears (u, v) ↦ (u, v + f(u)) with f any function at all
- Hénon maps (u, v) ↦ (1 - a u² + v, b u) with b ≠ 0
- left translations composed with the dilations (x, y, z) ↦ (tx, ty, t²z), t ≠ 0, of the Heisenberg group. So the claim also gives a similarity theorem for that noncommutative group.

## How it follows from the hypothesis

1. **Fibre selection (`finite_of_fibres`, `exists_fibre`).** Fix an infinite A in ℝ^d and an order σ. Fix coordinates one at a time. If each coordinate took only finitely many values on every fibre over the earlier ones, the pigeonhole principle would keep an infinite subset of A at every stage. After d stages that subset has at most one point, a contradiction. So there are an index i and a fibre, given by fixed values of the earlier coordinates, on which coordinate σ(i) takes an infinite set B of values.
2. **Nonlinear maps become affine on that fibre (`main`).** On the fibre, g_i and c_i are constant. Every triangular T with input order σ therefore sends B, in output coordinate τ(i), to an affine copy x + tB with t ≠ 0. The set B depends only on A and σ, not on T.
3. **Translation lemma (`exists_translate`).** If F and E in ℝ have positive measure, some translate of E meets F in positive measure. This is proved by computing the product measure of {(x, s) : x ∈ F, x + s ∈ E} in both orders.
4. **One set for finitely many patterns (`common_avoider`).** The hypothesis gives a positive-measure set for each B. Avoiding affine copies survives translating the set and passing to subsets. Induction with step 3 then gives one measurable F of positive measure that avoids every affine copy of all the sets B, over all m patterns and all d! input orders.
5. **Return to ℝ^d (`main`).** Let E = F × ... × F, which has positive measure. If T(A_k) were contained in E, then reading output coordinate τ(i) on the selected fibre would put an affine copy of B inside F, contradicting step 4. Because all factors are equal, the output order τ does not matter.

## Why the hypothesis is needed

For d = 1 the functions g and c are constants, so the triangular maps are exactly p ↦ x + tp with t ≠ 0. The case d = 1, m = 1 is therefore the conjecture itself, and the result cannot be proved without settling it. This includes fast-decaying patterns such as {2^(-n)}, for which the problem is open.

What is added beyond that case is the passage to d dimensions. The hypothesis concerns a two-parameter family of affine maps of the line. The conclusion defeats a family of maps with arbitrary functional parameters, in all coordinate orders at once, with one set. The hypothesis enters in step 4, where it is applied to the fibre sets B extracted in step 1 and not to the original patterns.

```lean
/-- A map of `ℝ^d` is triangular if, for some ordering `σ` of the input coordinates and some
ordering `τ` of the output coordinates, output coordinate `τ i` equals `g i p + c i p * p (σ i)`,
where `c i` never vanishes and `g i`, `c i` depend only on the earlier input coordinates
`p (σ j)`, `j < i`. No regularity of `g` and `c` is required. -/
def IsTriangular {d : ℕ} (T : (Fin d → ℝ) → (Fin d → ℝ)) : Prop :=
  ∃ (σ τ : Equiv.Perm (Fin d)) (g c : Fin d → (Fin d → ℝ) → ℝ),
    (∀ i p, c i p ≠ 0) ∧
    (∀ i p q, (∀ j, j < i → p (σ j) = q (σ j)) → g i p = g i q ∧ c i p = c i q) ∧
    ∀ i p, T p (τ i) = g i p + c i p * p (σ i)

/-- For finitely many infinite patterns in `ℝ^d` there is one measurable set of positive measure
containing no image of any of them under any triangular map, in any coordinate order. -/
def Result : Prop :=
  ∀ (d m : ℕ) (A : Fin m → Set (Fin d → ℝ)), (∀ n, (A n).Infinite) →
    ∃ E : Set (Fin d → ℝ), MeasurableSet E ∧
      0 < (MeasureTheory.volume : MeasureTheory.Measure (Fin d → ℝ)) E ∧
      ∀ (n : Fin m) (T : (Fin d → ℝ) → (Fin d → ℝ)), IsTriangular T → ¬ (T '' (A n) ⊆ E)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND

NOTES:

**Verdict:** not worth keeping as a consequence of the conjecture. It is correct, but it is the conjecture itself in an elementary d-dimensional wrapper.

**MATCH**
- The stated Claim is what `Result` says: any d, finitely many infinite patterns, one measurable E of positive measure, arbitrary g_i and c_i with c_i never zero, and all input and output orders.
- The listed examples do fit `IsTriangular`:
  - Diagonal, triangular and permutation matrices with translations, and shears, fit directly.
  - The Hénon map fits with input order (u, v): the output b·u comes first, then 1 − a u² + v.
  - Heisenberg left translation composed with dilation fits, with last coefficient t².
- One sentence of the commentary, outside the theorem, is now out of date. It says the problem is open for {2^(-n)}. arXiv 2611.02454 (Iosevich–Yavicoli, 2 Nov 2026) gives an exposition of an OpenAI proof covering {q^n} for every fixed q in (0,1), so q = 1/2 is included. That sentence must be corrected. I read only the abstract page and did not check the proof.

**FROM_WILD**
- The truth of `Result` does depend on the conjecture, because d = 1, m = 1 is exactly the hypothesis (up to null-measurable versus measurable). With the Lean proof of the other direction, `Result` and `Hypothesis` are equivalent. That makes it a restatement, not a new consequence.
- The added content is routine:
  - Pigeonhole finds one fibre on which a coordinate takes infinitely many values.
  - The hypothesis is instantiated on that one-dimensional set B.
  - Finitely many avoiding sets are combined by translating and intersecting.
  - The final set is the product F^d.
- The "nonlinear, infinite-dimensional" family is cosmetic. g_i and c_i depend only on coordinates that are frozen on the fibre, so each map is just x + tb there. No nonlinear map is ever confronted, which is also why no regularity is needed.
- It also misses the natural higher-dimensional target. The conjecture in arXiv 2512.02146 allows every T in GL_d(R). A generic invertible matrix with all entries nonzero is not triangular in any coordinate order, so this result does not give that conjecture.

**NOVELTY**
- I found no statement of this triangular-map, finitely-many-patterns version. This is a limited search, not proof of absence. An expert would probably regard it as a short remark.
- Searches covered: higher-dimensional and nonlinear versions, Heisenberg, homogeneous and locally compact groups, reduction from R^d to R, finitely many patterns and product sets, and 2026 papers.
- Closest work:
  - https://arxiv.org/html/2512.02146v1 states the R^d conjecture with GL_d copies. It shows that some d > 1 implies d = 1 by embedding and Fubini. I found no converse or triangular version there.
  - https://arxiv.org/abs/2611.19824 (Burgin–Yip, Nov 2026) replaces affine copies with polynomial and analytic images. I could read only the abstract, so overlap with its full text is not ruled out.
  - https://arxiv.org/html/2412.11062v2 is the survey. It covers bi-Lipschitz and topological variants, and I found no R^d-to-R reduction. The last part of the page was not read.
  - https://arxiv.org/abs/2611.02454 covers the geometric case.
  - https://arxiv.org/abs/2607.03584 covers two-fold sumsets with a geometric summand.
