# If Hopf's claim holds, every immersed S² × S² in a unit sphere has a direction of normal curvature at least √(3/2)

- Hypothesis: #43 S2 x S2 has no positive curvature ([file](../../hypotheses/043-s2-x-s2-has-no-positive-curvature.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-16
- Status: REJECTED
- Lean: [043-if-hopf-s-claim-holds-every-immersed-s-s-in-a-unit-sphere-ha-try2.lean](043-if-hopf-s-claim-holds-every-immersed-s-s-in-a-unit-sphere-ha-try2.lean)

## Result

Let F be any smooth immersion of S² × S² into ℝⁿ, for any n, whose image lies in the unit sphere. Then there are a point p and a nonzero tangent direction u such that every curve in S² × S² through p with velocity u is bent by F with Euclidean curvature at least √(3/2).

In a chart, a curve with velocity u and coordinate acceleration z has image velocity dF(u) and image acceleration D²F(u,u) + dF(z). The Lean statement says that for this p and u, and for all z,

(3/2) |dF(u)|⁴ ≤ |D²F(u,u) + dF(z)|².

Every great circle of the unit sphere has curvature 1, so the result gives a definite amount of forced extra bending, independent of n. In terms of the second fundamental form inside the sphere, some unit vector has |II(u,u)|² ≥ 1/2. The statement mentions no metric, connection or curvature tensor.

The theorem is conditional on the Hopf claim.

## How it follows from the hypothesis

1. Suppose the conclusion fails for F. Then for every point and every u ≠ 0 there is a z with |D²F(u,u) + dF(z)|² < (3/2)|dF(u)|⁴.
2. Pull back the Euclidean inner product by F. The chain rule for chart changes shows that the coordinate metric is ⟨dF u, dF v⟩ in every chart, so it is a smooth Riemannian metric (`sph_chain`, `sph_coordMetric`, `sphPull_smooth`).
3. Build the Christoffel field Γ as the tangential part of D²F, by inverting the Gram map of dF against a fixed basis. It is smooth because inversion of linear maps is smooth, and it satisfies the Koszul formula (`sph_gam_smooth`, `sph_christ`).
4. Put B(u,v) = D²F(u,v) − dF(Γ(u,v)), which is normal to the image. Differentiating ⟨dF Γ(v,w), dF z⟩ = ⟨D²F(v,w), dF z⟩ and using symmetry of third derivatives proves the Gauss equation ⟨R(u,v)v,u⟩ = ⟨B(v,v),B(u,u)⟩ − |B(u,v)|² (`sph_diffId`, `sph_gauss`).
5. Differentiating |F|² = 1 twice gives ⟨F, B(u,v)⟩ = −⟨dF u, dF v⟩ (`sph_unit1`, `sph_unit2`).
6. Since B is normal, step 1 gives |B(w,w)|² < (3/2)|dF w|⁴ for all w ≠ 0.
7. For an orthonormal pair a, b write x = B(a,a), y = B(b,b), d = B(a,b). Applying step 6 to a, b, a+b and a−b gives |x|² + |y|² < 3 and |x+y|² + 4|d|² < 6. Step 5 gives |x+y| ≥ 2. Hence ⟨x,y⟩ − |d|² > (3/4)|x+y|² − 3 ≥ 0.
8. Gram-Schmidt extends this to every independent pair (`sph_gs`, `sph_pos`). The pulled back metric then has positive sectional curvature everywhere, which contradicts the hypothesis.

## Why the hypothesis is needed

Steps 2 to 8 show only that a weakly bent immersion would induce positive sectional curvature. They give no contradiction by themselves, because positive curvature is possible on other four-manifolds. The Veronese embedding of the complex projective plane in a unit sphere has |II(u,u)|² = 1/3 for all unit u, which is below the threshold 1/2, so the same bound is false for that manifold. In this argument the exclusion of S² × S² comes from the Hopf claim.

The result is not a rewording of the claim. It concerns only immersions into unit spheres and gives a numerical bending bound, and no converse is asserted. It is also consistent with the standard example: the product of two spheres of radius 1/√2 has largest squared normal curvature 2, which exceeds 3/2.

The review notes supplied with this task report 2026 preprints that construct a positively curved metric on S² × S². If those are correct, the implication proved here remains valid, but it gives no unconditional information about the bending bound.

```lean
/-- A map `F` from `S² × S²` to `ℝⁿ`, written in the chart at `p`. -/
def sphCoordMap {n : ℕ} (F : HopfM → EuclideanSpace ℝ (Fin n)) (p : HopfM) (y : HopfV) :
    EuclideanSpace ℝ (Fin n) :=
  F ((extChartAt HopfI p).symm y)

/-- `F` is a smooth immersion: in every chart it is smooth with injective derivative. -/
def SphIsSmoothImmersion {n : ℕ} (F : HopfM → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ p : HopfM,
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (sphCoordMap F p) (extChartAt HopfI p).target ∧
    ∀ y ∈ (extChartAt HopfI p).target,
      Function.Injective (fderiv ℝ (sphCoordMap F p) y)

/-- Every smooth immersion of `S² × S²` into a unit sphere of any dimension has a point `p` and
a direction `u ≠ 0` such that each curve through `p` with velocity `u` (and any coordinate
acceleration `z`) has squared Euclidean curvature at least `3/2`. The image velocity is `dF u`
and the image acceleration is `D²F(u,u) + dF z`. -/
def Result : Prop :=
  ∀ (n : ℕ) (F : HopfM → EuclideanSpace ℝ (Fin n)),
    SphIsSmoothImmersion F → (∀ x, ‖F x‖ = 1) →
    ∃ (p : HopfM) (u : HopfV), u ≠ 0 ∧ ∀ z : HopfV,
      (3 / 2 : ℝ) * ‖fderiv ℝ (sphCoordMap F p) (extChartAt HopfI p p) u‖ ^ 4 ≤
        ‖fderiv ℝ (fderiv ℝ (sphCoordMap F p)) (extChartAt HopfI p p) u u
          + fderiv ℝ (sphCoordMap F p) (extChartAt HopfI p p) z‖ ^ 2
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN

NOTES:

**Verdict:** not worth keeping as a new result. It follows in one line from a published proposition combined with the Hopf claim. The hypothesis it depends on has also reportedly been refuted.

**MATCH**
- Result gives a point p and a direction u ≠ 0, chosen before z, with (3/2)|dF u|⁴ ≤ |D²F(u,u) + dF z|² for all z. That is "every curve through p with velocity u has Euclidean curvature at least √(3/2)".
- n is arbitrary, the image lies in the unit sphere, and the conditional status is stated.
- The reformulation |II(u,u)|² ≥ 1/2 inside the sphere is correct, because total squared curvature = 1 + |II|².
- The side remarks on CP² (total 4/3) and the product of two spheres of radius 1/√2 (total 2) are also correct.

**FROM_WILD**
- Failure of Result makes the induced metric positively curved. The Hopf claim is then what excludes S² × S².
- This step is needed: the Veronese CP² has squared curvature 4/3 < 3/2, so the bound fails for other closed four-manifolds.
- I found no unconditional proof:
  - Petrunin's theorem forces a sphere only below 2/√3 (squared 4/3). At equality it allows only spheres and Veronese-type projective planes. It does not reach 3/2.
  - By my own rough estimate, known pinching theorems for definite intersection forms reach only about |II|² < 0.39, not 1/2.
  - Chodosh–Li treat the optimal value for S² × S² as open and give the upper bound √(5/3), which is consistent with Result.
- Reservation: the hypothesis is used once, on the pulled-back metric. Result is in effect the Hopf claim restricted to metrics induced by weakly bent immersions. I count that as real use, but the added content is only the curvature estimate, which is already known.

**NOVELTY**
- Chodosh–Li, "Immersions with small normal curvature", Proposition 2: if a closed manifold is immersed in the unit ball with normal curvature < √(3/2), the induced metric is conformal to one of positive sectional curvature.
- The contrapositive plus the Hopf claim gives this result at once, with the same constant. It is also stronger, since it covers the unit ball and not just the unit sphere.
- They already use the same argument to get the √(3/2) lower bound for Sⁿ × S¹, which has no metric of positive Ricci curvature. Chow–Wan use the proposition again for three-manifolds.
- I did not find the S² × S² sentence conditional on Hopf written out anywhere. KNOWN therefore means "immediate corollary of a published proposition", not "found verbatim".

**Status of the hypothesis**
- Search results report a 2026 preprint by Brendle and Hung (listed as arXiv 2608.19068) constructing a positively curved metric on S² × S², with several follow-ups. I did not open or check these papers.
- If they are right, the hypothesis is false and the theorem says nothing about the bending bound. Result itself would remain an open question, not a refuted one.

**Searches**
- Petrunin, normal curvature, S² × S², Hopf and √(3/2)
- "Veronese minimizes normal curvatures"
- Gromov, immersions with small second fundamental form, products of spheres
- 2026 positive curvature on S² × S²
- Gauchman-type pinching with |h(u,u)|² < 1/2
- √(3/2) implying positive sectional curvature in dimension four

The arXiv papers were read through an automated page summariser, so check the wording of Proposition 2 before citing it.

**URLs**
- [Chodosh–Li, Immersions with small normal curvature](https://arxiv.org/html/2602.15728v1)
- [Petrunin, Veronese minimizes normal curvatures](https://arxiv.org/html/2408.05909v2)
- [Chow–Wan, Small Normal Curvature and Three-Manifold Topology](https://arxiv.org/html/2608.18002)
- [Petrunin, Gromov's tori are optimal](https://arxiv.org/pdf/2304.00886) (search result only)
- [Positively curved metrics on S² × S² via 2nd variation](https://arxiv.org/html/2612.15031) (search result only)
- [Rigidity and positive curvature near product metrics on S² × S²](https://arxiv.org/html/2612.00394) (search result only)
- [MathWorld, Hopf Conjecture](https://mathworld.wolfram.com/HopfConjecture.html) (search result only)
