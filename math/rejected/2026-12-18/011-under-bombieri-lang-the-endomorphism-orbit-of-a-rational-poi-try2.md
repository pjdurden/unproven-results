# Under Bombieri-Lang, the endomorphism orbit of a rational point on a variety of general type is not Zariski dense

- Hypothesis: #11 Bombieri-Lang conjecture ([file](../../hypotheses/011-bombieri-lang-conjecture.md), [Lean](../../formal/H011.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [011-under-bombieri-lang-the-endomorphism-orbit-of-a-rational-poi-try2.lean](011-under-bombieri-lang-the-endomorphism-orbit-of-a-rational-poi-try2.lean)

## Result
Let K be a number field and let X be a smooth, proper, integral K-variety of general type. Take any K-rational point x of X. Collect the points φ(x), where φ ranges over every K-endomorphism of X: dominant or not, invertible or not. This set is not Zariski dense in X.

The Result is strictly weaker than the Hypothesis and is not an instance of it. It fixes one rational point and moves it only by the endomorphism monoid of X. It says nothing about rational points outside that orbit, so the Hypothesis cannot be recovered from it.

## How it follows from the hypothesis
1. Let x be a rational point, so x = s(p) for a section s : Spec K → X with s ≫ f = 𝟙.
2. Let φ be a K-endomorphism, so φ ≫ f = f. Then s ≫ φ is again a section: (s ≫ φ) ≫ f = s ≫ (φ ≫ f) = s ≫ f = 𝟙. Its point is (s ≫ φ)(p) = φ(s(p)) = φ(x). So φ(x) is a K-rational point (lemma `endoOrbit_subset`).
3. Step 2 holds for every φ, so the whole endomorphism orbit of x lies inside the set of K-rational points of X.
4. Suppose the orbit were dense. A superset of a dense set is dense, so the K-rational points would be dense. That contradicts the Hypothesis applied to X (`main`).

## Why the hypothesis is needed
The endomorphism monoid of a variety of general type can contain infinitely many non-dominant maps. Each one sends x into its own proper closed image, and nothing unconditional stops the union of infinitely many such images from being Zariski dense. Controlling the dominant endomorphisms alone does not bound this orbit. The only available reason the orbit stays in a proper closed subset is that all of it consists of K-rational points, and that those are confined to a proper closed subset. That confinement is exactly the Bombieri-Lang input. Mathlib has no theory of endomorphisms of varieties of general type, so the Result cannot be reached there by any other route.

```lean
open AlgebraicGeometry CategoryTheory

/-- The orbit of a point `x` of a `K`-scheme `X` under all `K`-endomorphisms of `X`. -/
def endoOrbit {K : Type} [Field K] {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of K)) (x : X) : Set X :=
  {y | ∃ φ : X ⟶ X, φ ≫ f = f ∧ φ x = y}

/-- On a smooth proper integral variety of general type over a number field, the orbit of any
rational point under the full monoid of `K`-endomorphisms is not Zariski dense. -/
def Result : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of K)),
    AlgebraicGeometry.Smooth f → AlgebraicGeometry.IsProper f → IsGeneralType f →
    ∀ x ∈ rationalPoints f, ¬ Dense (endoOrbit f x)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **The English claim is wrong.** It says the Result is "strictly weaker" and that "the Hypothesis cannot be recovered from it." In fact the Lean `Result` is equivalent to `Hypothesis`. `endoOrbit` lets φ range over all K-endomorphisms, and that includes constant maps. Take any rational point y = s_y(p). The map φ := f ≫ s_y is a K-endomorphism, because φ ≫ f = f ≫ (s_y ≫ f) = f. Its value at x is y. So for any rational point x, `endoOrbit f x` contains every rational point. Step 2 of the proof shows the orbit lies inside the rational points, so the two sets are equal. "Orbit of x not dense" is then the same statement as "rational points not dense." If X has no rational point, both sides hold vacuously. The "Why the hypothesis is needed" section talks about non-dominant endomorphisms with proper images. It misses that constant maps alone already reach every rational point. So the Result is Bombieri–Lang restated, not a weakening.
- **FROM_WILD:** The proof uses the hypothesis only through a trivial subset-of-dense-set argument, and the statement is just a restatement of the hypothesis. Both are NO conditions under the rules.
- **The search found nothing on this.** One query on endomorphism orbits, general type and Bombieri–Lang found papers on Zariski-dense-orbit dynamics and Bombieri–Lang surveys. None states this result, which is expected since it is just a disguised form of the conjecture. One 2026 preprint mentions an unverified announcement by Alpöge of a proof of Vojta's conjecture, which would imply Bombieri–Lang. I could not confirm it.
- **Verdict: discard.** It adds nothing beyond the hypothesis, and the write-up misstates how it relates to it.

Sources:
- [Ghioca–Saleh, Zariski dense orbits](https://www.math.ubc.ca/~dghioca/papers/Zariski_dense_orbits_final_revision.pdf)
- [Remarks on endomorphisms and rational points (arXiv:1001.1150)](https://arxiv.org/pdf/1001.1150)
- [Recent progress on the geometric Bombieri–Lang conjecture (arXiv:2607.02165)](https://arxiv.org/pdf/2607.02165)
- [On Serre's uniformity question and the Bombieri–Lang conjecture (arXiv:2612.13015)](https://arxiv.org/pdf/2612.13015)
- [arXiv:2108.11595](https://arxiv.org/abs/2108.11595)
- [On the Bombieri–Lang Conjecture over finitely generated fields (arXiv:2012.15765)](https://arxiv.org/pdf/2012.15765)
