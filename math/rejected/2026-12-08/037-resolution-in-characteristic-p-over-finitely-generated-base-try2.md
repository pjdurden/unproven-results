# Resolution in characteristic p over finitely generated base rings

- Hypothesis: #37 Resolution of singularities in characteristic p ([file](../../hypotheses/037-resolution-of-singularities-in-characteristic-p.md), [Lean](../../formal/H037.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [037-resolution-in-characteristic-p-over-finitely-generated-base-try2.lean](037-resolution-in-characteristic-p-over-finitely-generated-base-try2.lean)

## Result
Fix a perfect field k of characteristic p > 0. Let R be any commutative ring with a ring map φ : k → R that makes R a finitely generated k-algebra. Examples are polynomial rings over k, coordinate rings of k-curves, and non-reduced bases such as k[t]/(t²). Let X be an integral scheme that is separated and of finite type over Spec R. Then there is an integral scheme Y, smooth over k, with a proper morphism f : Y → X. The map f is an isomorphism over some nonempty open subset of X. Its composite Y → X → Spec R → Spec k is the structure map of Y.

So a whole family of integral schemes over a finite-type k-base can be resolved at once by one smooth total space. This holds whatever the base ring is like (singular, non-reduced, or of any dimension). The base does not have to be a field, and it does not have to be smooth.

## How it follows from the hypothesis
1. Let g : Spec R → Spec k be `Spec.map φ`. φ is of finite type, so `HasRingHomProperty.Spec_iff` makes g locally of finite type.
2. g is a morphism between affine schemes, so it is quasi-compact and separated (affine morphisms are both).
3. Locally of finite type, quasi-compact and separated are all stable under composition. So the composite sX ≫ g : X → Spec k makes X a variety over k in the sense of the Hypothesis: integral, separated and of finite type.
4. Apply the Hypothesis to (k, p, X, sX ≫ g). This gives an integral Y, smooth over k, with a proper birational f : Y → X satisfying f ≫ sX ≫ g = sY. That is exactly the Result.

## Why the hypothesis is needed
Take R = k and φ = id. Then Result is exactly resolution of singularities for all varieties over perfect fields of characteristic p, in every dimension. That statement is open from dimension 4 upward. So Result cannot be proved without something as strong as the Hypothesis. The Hypothesis only covers varieties over a field. The extra content of Result is that it extends to arbitrary finitely generated base rings by changing which scheme is regarded as "the variety". This uses the fact that finite type and separatedness pass through the affine base map Spec R → Spec k.

```lean
open AlgebraicGeometry CategoryTheory

def Result : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] (p : ℕ), p.Prime → CharP k p →
    ∀ (R : Type) [CommRing R] (φ : k →+* R), φ.FiniteType →
    ∀ (X : Scheme.{0}) (sX : X ⟶ Spec (CommRingCat.of R)),
      IsIntegral X → LocallyOfFiniteType sX → QuasiCompact sX → IsSeparated sX →
      ∃ (Y : Scheme.{0}) (sY : Y ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ X),
        IsIntegral Y ∧ Smooth sY ∧
        f ≫ sX ≫ Spec.map (CommRingCat.ofHom φ) = sY ∧
        IsProper f ∧ IsBirationalMorphism f
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The formal content of the English "Result" section matches the Lean. Fix a perfect field k of characteristic p, a finite-type k-algebra R, and an integral X that is separated and finite type over R. Then there is an integral Y, smooth over k, with a proper birational map Y → X whose composite down to Spec k is the structure map of Y. But the English claims more than the Lean says:
  - It says "a whole family of integral schemes over a finite-type k-base can be resolved at once by one smooth total space." Result says nothing about families: nothing about fibres over Spec R, flatness, or resolving fibres at the same time. It resolves one integral scheme X. Calling Y a "total space" that resolves a family is not in the statement.
  - "Whatever the base ring is like (singular, non-reduced…)" is decoration. X is integral, so a non-reduced R only matters through which closed subscheme X maps into.
  
  Because of this overclaiming, the answer is NO.
- **FROM_WILD.** Result does use the wild hypothesis, but only in a trivial way. The proof goes:
  1. Spec R → Spec k is affine and of finite type.
  2. So X → Spec R → Spec k is separated and of finite type.
  3. So X is a k-variety in the Hypothesis's sense. Apply the Hypothesis once.
  
  So Result is the Hypothesis plus three standard closure facts about morphism properties. It is logically equivalent to the Hypothesis: take R = k and φ = id to get the Hypothesis back. That makes it a restatement with the structure map reparametrised, which is NO by the rules.
- **NOVELTY.** "A scheme of finite type over a finitely generated k-algebra is of finite type over k" is a textbook fact (transitivity of finite type; cf. Hartshorne II.3, Stacks Project). Resolution for such X is just resolution for k-varieties. The search turned up nothing treating this reframing as a separate result, because it isn't one. The underlying problem's status is well documented: open in dimension above 3, with Abhyankar and Cutkosky covering dimension 3 and below. Not worth keeping.
- Searched: "resolution of singularities positive characteristic scheme of finite type over finitely generated k-algebra is a variety over k".
- Sources:
  - [Hauser, Problem PosChar](https://homepage.univie.ac.at/herwig.hauser/Publications/Problem_PosChar.pdf)
  - [Cutkosky, arXiv math/0606530](https://arxiv.org/abs/math/0606530)
  - [Kawanoue, arXiv math/0607009](https://arxiv.org/abs/math/0607009)
  - [Urabe, arXiv math/9901048](https://arxiv.org/pdf/math/9901048)
  - [Hauser–Perlega, arXiv 1802.05010](https://arxiv.org/pdf/1802.05010)
  - [Wikipedia: Resolution of singularities](https://en.wikipedia.org/wiki/Resolution_of_singularities)
