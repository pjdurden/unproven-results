# Every proper variety over a perfect field of characteristic p is birational to a smooth proper variety

- Hypothesis: #37 Resolution of singularities in characteristic p ([file](../../hypotheses/037-resolution-of-singularities-in-characteristic-p.md), [Lean](../../formal/H037.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [037-every-proper-variety-over-a-perfect-field-of-characteristic-try2.lean](037-every-proper-variety-over-a-perfect-field-of-characteristic-try2.lean)

## Result
Let k be a perfect field of characteristic p > 0. Let X be an integral, separated k-scheme that is of finite type and universally closed over k, so X is a complete (proper) variety. Then there is an integral k-scheme Y that is both smooth and proper over k, together with a k-morphism f : Y → X that restricts to an isomorphism over some nonempty open subset of X. So every complete variety in characteristic p has a smooth complete birational model. Without the hypothesis this is open in dimension 4 and higher.

## How it follows from the hypothesis
1. Fix k, p and a complete variety X with structure map sX. Being of finite type, quasi-compact and separated over k is exactly what the hypothesis needs, so it gives an integral Y, a smooth structure map sY, and a proper morphism f : Y → X with f ≫ sX = sY. It also gives a nonempty open U of X over which f restricts to an isomorphism.
2. The structure map sX is separated, universally closed and locally of finite type, so it is proper.
3. Proper morphisms are closed under composition. Since sY = f ≫ sX, with f proper (step 1) and sX proper (step 2), sY is proper. So Y is a smooth proper k-variety.
4. Keep the open set U and the isomorphism over it from step 1. Together, these give the birational smooth proper model.

## Why the hypothesis is needed
A smooth complete model of a complete variety is a strong statement. It is known in characteristic 0 by Hironaka. In characteristic p it is known up to dimension 3 (Abhyankar, Cossart and Piltant). In dimension 4 and higher over a perfect field of characteristic p it is open. Generic smoothness only gives a smooth open piece of X, which is not proper. Alteration methods only give a smooth proper variety that maps to X generically finitely, not birationally. So the birational smooth proper Y comes only from the resolution in the hypothesis. Properness of Y then comes from properness of the resolution map, composed with the properness of X.

```lean
open AlgebraicGeometry CategoryTheory

/-- Every complete variety over a perfect field of characteristic `p` admits a smooth
proper integral birational model: a smooth proper integral `k`-scheme `Y` with a
`k`-morphism `Y ⟶ X` that is an isomorphism over a nonempty open subset of `X`. -/
def Result : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] (p : ℕ), p.Prime → CharP k p →
    ∀ (X : Scheme.{0}) (sX : X ⟶ Spec (CommRingCat.of k)),
      IsIntegral X → LocallyOfFiniteType sX → QuasiCompact sX → IsSeparated sX →
      UniversallyClosed sX →
      ∃ (Y : Scheme.{0}) (sY : Y ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ X),
        IsIntegral Y ∧ Smooth sY ∧ IsProper sY ∧ f ≫ sX = sY ∧
          ∃ U : X.Opens, (U : Set X).Nonempty ∧ IsIso (morphismRestrict f U)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English body says exactly what Result says. X is an integral, separated, finite-type, universally closed k-scheme over a perfect field of characteristic p. Y is integral, smooth and proper over k, with a k-morphism Y → X that is an isomorphism over a nonempty open subset of X. The title says "birational to", which is a little weaker than having a morphism, but the body states the morphism version, so it adds nothing beyond Result.
- **FROM_WILD:** NO. Result is the hypothesis restricted to complete X, plus one standard step: proper composed with proper is proper. It is a special case, so the hypothesis is used only by instantiation. It is also not a weaker statement in substance. By Nagata compactification, "every complete variety has a smooth complete birational model" is the usual equivalent form of the open problem. You compactify any X, resolve the compactification, and take the preimage of X. So Result is a restatement of the conjecture, not a new consequence of it. The "Why the hypothesis is needed" section only confirms that Result is as hard as the hypothesis. It says nothing about the hypothesis yielding anything new.
- **NOVELTY:** The smooth projective or proper model statement is the textbook form of the problem. It is known in dimension ≤3 (Abhyankar; Cossart–Piltant) and open in dimension ≥4. Cutkosky lists "every projective variety of dimension n is birational to a nonsingular projective variety" as the open problem. Search: "resolution of singularities positive characteristic proper variety smooth projective birational model … Cossart Piltant open dimension 4". Sources: [Cutkosky, math/0606530](https://arxiv.org/pdf/math/0606530), [Cossart–Piltant, arXiv:1412.0868](https://arxiv.org/pdf/1412.0868), [Piltant notes](https://lmv.math.cnrs.fr/wp-content/uploads/2011/06/pdf_sing2010_piltant.pdf), [Wikipedia](https://en.wikipedia.org/wiki/Resolution_of_singularities).
- **Verdict:** Not worth keeping. It is a trivial corollary that is equivalent to the hypothesis itself.
