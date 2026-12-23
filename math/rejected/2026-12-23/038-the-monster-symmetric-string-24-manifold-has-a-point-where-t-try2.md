# The Monster-symmetric string 24-manifold has a point where the tangent-twisted Â-density differs from 24 times the plain Â-density

- Hypothesis: #38 Monster manifold ([file](../../hypotheses/038-monster-manifold.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [038-the-monster-symmetric-string-24-manifold-has-a-point-where-t-try2.lean](038-the-monster-symmetric-string-24-manifold-has-a-point-where-t-try2.lean)

## Result
There is a connected, closed, smooth 24-dimensional string manifold M with three things on it:
- a smooth injective map f into some ℝ^N, with a pointwise orthonormal frame v defining an orientation;
- a faithful smooth action of a finite simple group of Monster order;
- a point p where the local index densities of two Dirac operators are not proportional by the rank. At p, the top-degree coefficient of the Chern-Weil form Â(TM)·ch(TM⊗ℂ) is not 24 times the top-degree coefficient of Â(TM).

The Result does not state either genus value. It replaces the two global integral conditions by a pointwise statement about the curvature of the embedded manifold, while keeping the Monster action. Writing ch = 24 + (higher terms), the Result says that at p the 24-form Â·(ch − 24) is nonzero. So at p the Pontryagin forms of the embedding cannot all vanish in the degrees that contribute to Â·(ch − 24).

## How it follows from the hypothesis
1. Unpack the hypothesis to get M, the embedding f, the frame v with Â(M) = 1 and Â(M, TM) = 0, and the Monster action. The manifold, the string structure, the embedding, the frame and the action are passed on to the Result unchanged.
2. Suppose, for contradiction, that at every point p the top coefficient of Â·ch equals 24 times the top coefficient of Â.
3. Then the twisted integrand equals 24 times the untwisted integrand as functions on M. The Bochner integral pulls out constant multiples with no integrability assumption (`integral_const_mul`), so Â(M, TM) = 24 · Â(M).
4. Plug in the hypothesis values: 0 = 24 · 1, which is a contradiction. So a point p as in the Result exists.

## Why the hypothesis is needed
The point p comes only from the two genus values: Â(M) = 1 together with Â(M, TM) = 0 rules out the pointwise identity. The conclusion keeps these, in pointwise form, on the same manifold that carries the string structure and the faithful smooth Monster action. Known constructions do not give this combination:
- A Monster action on a surface times a torus has only 2-dimensional curvature. There the top coefficients vanish and the identity holds at every point.
- Equivariant connected sums along free orbits change Â by multiples of the group order.

Mathlib also cannot build a group of Monster order. So without the hypothesis there is nothing in Lean to put in the existential.

Two limits. The derivation itself is short: it is steps 2 to 4 above. And the Result keeps much of the hypothesis as it is.

```lean
/-- A connected closed smooth string 24-manifold, embedded in Euclidean space with an oriented
frame, carrying a faithful smooth action of a finite simple group of Monster order, with a point
where the top-degree part of `Â(TM) ch(TM ⊗ ℂ)` is not `24` times the top-degree part of `Â(TM)`. -/
def Result : Prop :=
  ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace E24 M)
    (_ : IsManifold I24 ((⊤ : ℕ∞) : WithTop ℕ∞) M) (_ : IsManifold I24 1 M)
    (_ : T2Space M) (_ : CompactSpace M) (_ : ConnectedSpace M),
    IsStringManifold M ∧
    (∃ (N : ℕ) (f : M → EuclideanSpace ℝ (Fin N))
      (v : (p : M) → Fin 24 → TangentSpace I24 p),
      ContMDiff I24 (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin N)))
        ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧
      Function.Injective f ∧
      IsOrientedFrame f v ∧
      ∃ p : M, topCoeff (ahatForm f v p * chForm f v p) ≠ 24 * topCoeff (ahatForm f v p)) ∧
    ∃ (G : Type) (_ : Group G) (_ : MulAction G M),
      IsMonster G ∧ FaithfulSMul G M ∧
      ∀ g : G, ContMDiff I24 I24 ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : M => g • p)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH:** The English matches the Lean Result. It is a connected closed smooth string 24-manifold with an injective smooth map into ℝ^N, a pointwise orthonormal frame that fixes an orientation, and a faithful smooth action of a finite simple group of Monster order. It also has a point where topCoeff(Â·ch) ≠ 24·topCoeff(Â). The line about Pontryagin forms not all vanishing at p is a correct reading of Â·(ch−24) ≠ 0 there, not an extra claim. The title says "The Monster-symmetric … manifold", which suggests the manifold is unique. That is careless wording, not a change to what is claimed.
- **FROM_WILD: NO.** The Result is the Hypothesis with its conclusion weakened.
  - The open part of Hirzebruch's question is the faithful Monster action. The Result copies that conjunct word for word from the Hypothesis, together with the string structure, the embedding and the frame. Nothing is derived from it.
  - The only real step is: if the twisted density equalled 24 times the plain density everywhere, then ∫ twisted = 24·∫ plain, so 0 = 24, which is false. That step uses only the two genus values. Those values are the known part: Mahowald–Hopkins proved a string manifold with Â = 1 and Â(M, TM⊗ℂ) = 0 exists, and Milivojević gave an elementary construction up to rational homotopy.
  - So the Monster assumption is decorative. It goes in and comes out unchanged and does no work. Without the action, the pointwise statement follows from known mathematics.
  - The submission itself says the Result "keeps much of the hypothesis as it is" and that the derivation is three lines.
  - The argument that "Mathlib can't build a group of Monster order, so the hypothesis is needed" is about what Lean can express, not about mathematics. It does not make the result depend on the wild part.
  - In effect this is a special case of the hypothesis, so it is not worth keeping.
- **NOVELTY:** I found no source stating this pointwise density form. It is trivial, though, so nobody would publish it. One search ("Hirzebruch prize question 24-dimensional string manifold Monster action Â genus twisted tangent bundle") confirmed two things:
  - Existence of the manifold is settled (Mahowald–Hopkins).
  - The Monster action is still open. Ando–Hopkins–Rezk conjecture it for the 24n-dimensional generalisation.
- Sources:
  - [arXiv 2103.11413](https://arxiv.org/pdf/2103.11413)
  - [Milivojević, rational Hirzebruch manifold](https://www.math.uwaterloo.ca/~amilivoj/rationalHirzebruchmanifold.pdf)
  - [arXiv 1911.10534 (Ando–Hopkins–Rezk orientation surjective)](https://arxiv.org/pdf/1911.10534)
  - [arXiv 1211.6949](https://arxiv.org/pdf/1211.6949)
