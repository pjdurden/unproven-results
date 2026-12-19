# Every variety over a perfect field of characteristic p is the proper surjective image of a smooth variety

- Hypothesis: #37 Resolution of singularities in characteristic p ([file](../../hypotheses/037-resolution-of-singularities-in-characteristic-p.md), [Lean](../../formal/H037.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [037-every-variety-over-a-perfect-field-of-characteristic-p-is-th-try1.lean](037-every-variety-over-a-perfect-field-of-characteristic-p-is-th-try1.lean)

## Result
Let k be a perfect field of characteristic p > 0 and let X be a variety over k (integral, separated, of finite type). Then there is a smooth integral k-scheme Y and a proper k-morphism f : Y → X that is **surjective** on points. So X is covered, through a proper map, by a smooth variety. Without the hypothesis, the closest known statement of this kind is de Jong's alterations theorem, which is not in Mathlib.

## How it follows from the hypothesis
1. Apply the hypothesis to X. This gives a smooth integral k-scheme Y and a proper k-morphism f : Y → X, together with a nonempty open U of X such that the restriction f⁻¹(U) → U is an isomorphism.
2. f is proper, so it is universally closed and therefore a closed map. Hence the image of f is closed in X.
3. The restriction f⁻¹(U) → U is an isomorphism, so it is surjective. On points, the restriction agrees with f, because restricting does not change where a point goes. So U lies inside the image of f.
4. X is integral, so its underlying space is irreducible. A nonempty open subset of an irreducible space is dense, so U is dense.
5. The image of f is closed (step 2) and contains the dense set U (steps 3 and 4). So it contains the closure of U, which is all of X. Hence f is surjective.

## Why the hypothesis is needed
To prove the Result without the hypothesis you need, for every variety in positive characteristic, a smooth variety that maps properly onto it. In any dimension that is de Jong's alterations theorem, and neither that theorem nor any substitute is in Mathlib. Simple tricks do not help. Taking Y = X fails because X need not be smooth. Taking Y empty is not allowed because Y must be integral. A finite disjoint union of smooth pieces is not integral, and its natural maps to X are not proper. In the proof, the hypothesis supplies the smooth proper model. The topology (closed image plus a dense open set) then turns "isomorphism over a dense open" into "surjective everywhere".

```lean
open AlgebraicGeometry CategoryTheory

/-- Every variety over a perfect field of characteristic `p > 0` is the image of a
smooth integral `k`-scheme under a proper surjective `k`-morphism. -/
def Result : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] (p : ℕ), p.Prime → CharP k p →
    ∀ (X : Scheme.{0}) (sX : X ⟶ Spec (CommRingCat.of k)),
      IsIntegral X → LocallyOfFiniteType sX → QuasiCompact sX → IsSeparated sX →
      ∃ (Y : Scheme.{0}) (sY : Y ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ X),
        IsIntegral Y ∧ Smooth sY ∧ f ≫ sX = sY ∧ IsProper f ∧ Surjective f
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English matches Result. The Lean statement does not say Y is of finite type or separated, but both follow. f is proper, so it is separated and of finite type. X is of finite type and separated over k, so Y is too. So calling Y a "smooth variety" in the English is fair, and the English claims nothing beyond Result.
- **FROM_WILD:** Result is a known theorem. It is de Jong's alterations theorem (1996, Theorem 4.1, with the perfect-field refinement). That theorem says every variety X over a field k has an alteration Y → X: a proper, dominant, generically finite morphism from an integral, regular, projective Y. When k is perfect, Y can be taken smooth over k. A proper dominant map is closed with dense image, so it is surjective. That is exactly Result. Result is also a strictly weaker consequence of the hypothesis: it drops "birational" down to "surjective". The topology step (closed image containing a dense open) is routine. The writeup itself names de Jong as "the closest known statement", but de Jong's theorem is not just close: it implies Result outright. Being absent from Mathlib does not make a statement open. The hypothesis is only used as a shortcut to a theorem that has been known for 30 years.
- **NOVELTY:** One web search. de Jong's original paper is listed in the sources, and the perfect-field version (smooth Y over k) is restated in Bhatt's alterations notes and the CMI alterations slides. Not worth keeping.

Sources:
- [de Jong, Smoothness, semi-stability and alterations, Publ. IHÉS 83 (1996)](https://www.numdam.org/item/PMIHES_1996__83__51_0.pdf)
- [Bhatt, alterations notes (umich)](https://public.websites.umich.edu/~bhattb/math/alterationsepsilon.pdf)
- [CMI alterations slides](https://www.cmi.ac.in/~ayannath/alterations-slides.pdf)
- [Geisser, de Jong notes](https://www2.rikkyo.ac.jp/web/geisser/dejong.pdf)
