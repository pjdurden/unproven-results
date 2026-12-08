# Smooth proper varieties of general type over a number field are not unirational

- Hypothesis: #11 Bombieri-Lang conjecture ([file](../../hypotheses/011-bombieri-lang-conjecture.md), [Lean](../../formal/H011.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [011-smooth-proper-varieties-of-general-type-over-a-number-field-try2.lean](011-smooth-proper-varieties-of-general-type-over-a-number-field-try2.lean)

## Result

Let K be a number field and let X be a smooth, proper, integral K-scheme of general type. Take any n, any nonzero polynomial q ∈ K[x_1, …, x_n], and let D(q) = Spec K[x_1, …, x_n][1/q] be the corresponding principal open subset of affine n-space over K. Then no K-morphism D(q) → X has Zariski-dense image.

Every nonempty open subset of affine space contains some D(q), and a dominant map stays dominant when restricted to a smaller nonempty open set. So the Result says that X has no dominant rational map from any affine space A^n_K. In other words, X is not unirational over K.

## How it follows from the hypothesis

1. **A K-point for each good v.** Take v ∈ K^n with q(v) ≠ 0. By the universal property of localization, evaluation at v extends to a ring map φ_v : K[x][1/q] → K. This map sends p to p(v) for every polynomial p (`evalAway`, `evalAway_algebraMap`).
2. **These are sections.** φ_v composed with the K-algebra structure map is the identity of K. Applying Spec, s_v = Spec φ_v is a section of D(q) → Spec K. So the image of the unique point of Spec K, which is the prime ker φ_v, lies in rationalPoints of D(q) (`kpoint_mem`).
3. **Nothing nonzero vanishes at every good v.** Write a = p/y. Suppose φ_v(a) = 0 for every v with q(v) ≠ 0. Then p(v) = 0 at every such v, so p·q vanishes at every point of K^n. K is infinite, so `MvPolynomial.funext` gives p·q = 0. Since q ≠ 0 and the polynomial ring is a domain, p = 0, and so a = 0 (`eq_zero_of_evalAway`).
4. **K-points of D(q) are dense.** In any prime spectrum, a set whose vanishing ideal is ⊥ is dense, because its closure is zeroLocus(⊥), which is everything (`dense_of_vanish`). Step 3 shows that the vanishing ideal of the K-points is ⊥. Here K is infinite because it has characteristic zero (`dense_rationalPoints_principalOpen`).
5. **K-points push forward.** Let g : D(q) → X satisfy g ≫ f = (structure map). If s is a K-section of D(q), then s ≫ g is a K-section of X, and it hits g(s(p)). So g maps rationalPoints of D(q) into rationalPoints of X (`hsub`).
6. **Density transfers.** Suppose g has dense range. g is continuous and the K-points of D(q) are dense, so the image of the K-points is dense in X. By step 5, rationalPoints f contains that image, so rationalPoints f is dense. This contradicts the hypothesis applied to (K, X, f).

## Why the hypothesis is needed

The Result says that a variety of general type cannot be dominated by affine space. The classical proof uses birational geometry: pull back pluricanonical forms and use that Kodaira dimension is a birational invariant. Mathlib has none of these tools, and the stalkwise `IsGeneralType` predicate gives no other route to the conclusion.

Working on D(q) alone gives no contradiction either, because affine space carries everywhere-regular pluricanonical forms such as (dx_1 ∧ … ∧ dx_n)^m. The geometric conclusion comes entirely from the arithmetic hypothesis. The proof shows that K-points of affine space are Zariski dense (steps 1 to 4) and carries them along g. Bombieri-Lang then forbids their image from being dense in X.

```lean
open AlgebraicGeometry CategoryTheory

/-- The principal open `D(q) = Spec K[x_1, ..., x_n][1/q]` of affine `n`-space over `K`,
with its structure morphism to `Spec K`. -/
def principalOpenStructure (K : Type) [Field K] {n : ℕ} (q : MvPolynomial (Fin n) K) :
    Spec (CommRingCat.of (Localization.Away q)) ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom
    ((algebraMap (MvPolynomial (Fin n) K) (Localization.Away q)).comp MvPolynomial.C))

/-- A smooth proper variety of general type over a number field is not unirational:
no `K`-morphism from a nonempty principal open of affine `n`-space has dense image. -/
def Result : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of K)),
    AlgebraicGeometry.Smooth f → AlgebraicGeometry.IsProper f → IsGeneralType f →
    ∀ (n : ℕ) (q : MvPolynomial (Fin n) K), q ≠ 0 →
    ∀ g : Spec (CommRingCat.of (Localization.Away q)) ⟶ X,
      g ≫ f = principalOpenStructure K q →
      ¬ Dense (Set.range (fun y => g y))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The Lean Result says: for a number field K and X smooth, proper, integral and of general type over K, no K-morphism from a nonempty principal open D(q) ⊂ A^n_K has dense image. The English says the same thing. The step from "no dominant map from any D(q)" to "not unirational over K" is correct: every nonempty open subset of A^n contains some D(q). Two caveats about the modelling, neither of which changes the match:
  - `IsGeneralType` is an unusual stalk-by-stalk stand-in for maximal Kodaira dimension.
  - The n = 0 case is harmless because d > 0.
- **From wild: no.** The Result is classical and needs no arithmetic. In characteristic 0, a variety that is unirational over K is unirational over the algebraic closure, so it is uniruled and has Kodaira dimension −∞. Kodaira dimension is a birational invariant, so a variety of general type (κ = dim > 0) cannot be unirational. This holds over any field of characteristic 0, not just number fields.
  - The proof's own "Why the hypothesis is needed" section admits that Bombieri–Lang stands in for birational geometry missing from Mathlib, not for any real mathematical input.
  - The hypothesis is used only in a trivial way. The proof shows that the K-points of affine space are dense, pushes them forward along g, and quotes Bombieri–Lang to get a contradiction. That proves a known theorem through a much stronger open conjecture. It's a formalisation shortcut, not a consequence that depends on the conjecture.
- **Novelty: known.** "General type ⇒ not uniruled ⇒ not unirational" is a textbook fact (Kollár, *Rational Curves on Algebraic Varieties*; standard birational-geometry notes). The Bombieri–Lang version is also folklore: Bombieri–Lang implies that varieties with potentially dense rational points are not of general type, which covers unirational ones.
- **Search:** "varieties of general type are not unirational Kodaira dimension birational invariant uniruled". It confirmed that Kodaira dimension is a birational invariant, that uniruled varieties have κ = −∞, and the definitions of unirational and uniruled.
- **Verdict:** not worth keeping. It's a known theorem derived from a much stronger conjecture.

Sources:
- [Kodaira dimension (Wikipedia)](https://en.wikipedia.org/wiki/Kodaira_dimension)
- [General type (Wikipedia)](https://en.wikipedia.com/wiki/General_type)
- [McKernan, UCSD 207A lecture 9](https://mathweb.ucsd.edu/~jmckerna/Teaching/14-15/Spring/207A/l_9.pdf)
- [Birational geometry (Wikipedia)](https://en.wikipedia.org/wiki/Birational_geometry)
- [Abramovich, Moduli theory and arithmetic of algebraic varieties, arXiv math/0311465](https://arxiv.org/pdf/math/0311465)
