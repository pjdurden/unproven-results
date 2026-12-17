# Every variety over a perfect field of positive characteristic has a nonempty smooth open subset

- Hypothesis: #37 Resolution of singularities in characteristic p ([file](../../hypotheses/037-resolution-of-singularities-in-characteristic-p.md), [Lean](../../formal/H037.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [037-every-variety-over-a-perfect-field-of-positive-characteristi-try1.lean](037-every-variety-over-a-perfect-field-of-positive-characteristi-try1.lean)

## Result
Let `k` be a perfect field of characteristic `p > 0` and let `X` be a variety over `k`: an integral, separated scheme of finite type over `k`. Then `X` has a nonempty open subscheme `U` that is smooth over `k`. In other words, the smooth locus of every such variety is nonempty.

## How it follows from the hypothesis
1. Apply the hypothesis to `X`. This gives a smooth integral `k`-scheme `Y` with structure map `sY`, a `k`-morphism `f : Y ⟶ X` with `f ≫ sX = sY`, and a nonempty open `U ⊆ X` such that the restriction `g := f|_U : f⁻¹(U) ⟶ U` is an isomorphism.
2. Take this `U` as the witness. It is nonempty by step 1.
3. The basic restriction identity `g ≫ ι_U = ι_{f⁻¹U} ≫ f` holds. Since `g` is invertible, `ι_U ≫ sX = g⁻¹ ≫ (g ≫ ι_U) ≫ sX`.
4. Substitute the identity from step 3 and then `f ≫ sX = sY`. This gives `ι_U ≫ sX = g⁻¹ ≫ ι_{f⁻¹U} ≫ sY`.
5. `g⁻¹` is an isomorphism, so it is an open immersion and therefore smooth. `ι_{f⁻¹U}` is an open immersion, so it is smooth. `sY` is smooth by the hypothesis. A composite of smooth morphisms is smooth, so `U ⟶ Spec k` is smooth.

## Why the hypothesis is needed
Nothing in Mathlib says that a variety has any smooth point at all. Getting a nonempty smooth open subset from first principles takes the theory of generic smoothness: separable transcendence bases for function fields over perfect fields, the Jacobian criterion, and openness of the smooth locus. Mathlib proves none of these. Under the hypothesis, the claim reduces to moving smoothness across the isomorphism `f⁻¹(U) ≅ U` that the birational resolution supplies. The smooth variety `Y` is what produces smooth points on `X`.

```lean
open AlgebraicGeometry CategoryTheory

/-- Generic smoothness for varieties over perfect fields of positive characteristic:
every integral, separated `k`-scheme of finite type has a nonempty open subscheme
that is smooth over `k`. -/
def Result : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] (p : ℕ), p.Prime → CharP k p →
    ∀ (X : Scheme.{0}) (sX : X ⟶ Spec (CommRingCat.of k)),
      IsIntegral X → LocallyOfFiniteType sX → QuasiCompact sX → IsSeparated sX →
      ∃ U : X.Opens, (U : Set X).Nonempty ∧ Smooth (U.ι ≫ sX)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English says what the Lean `Result` says and nothing more. Both take a perfect field k of characteristic p > 0 and an integral, separated k-scheme X of finite type. Both conclude that X has a nonempty open U with U → Spec k smooth. The Lean definition of "variety" (integral, locally of finite type, quasi-compact, separated) agrees with the English one.
- **From the wild part.** No. The Result is generic smoothness over a perfect field, which is standard textbook material (Hartshorne; Stacks Project). An integral variety over a perfect field is geometrically reduced, so its smooth locus is dense and open, and in particular nonempty. The proof uses the hypothesis only to move smoothness from Y across the isomorphism f⁻¹(U) ≅ U given by birationality. The hard part of the conjecture, that f is *proper*, is never used. A smooth Y that is merely birational to X, with no properness, already gives the Result, and generic smoothness supplies that Y trivially by taking Y = U. So the Result is a weak, decorative consequence. The "why the hypothesis is needed" section only shows that Mathlib lacks this theorem. That is a library gap, not a mathematical dependence on resolution of singularities.
- **Novelty.** Known. Stacks Project Lemma 33.25.8 (tag 0B8X): over a perfect field, the smooth locus of a reduced, locally algebraic k-scheme equals its regular locus and is a dense open subscheme. Lemma 33.25.7 (tag 056V): a reduced scheme locally of finite type over k is geometrically reduced exactly when it contains a dense open that is smooth over k. Lemma 33.36.10 (tag 0CCF) gives the characteristic-p version.
- **Verdict.** Not worth keeping. It is a known theorem derived from an open conjecture, and it does not use the conjecture's real content (properness).

Sources:
- [Stacks Project, tag 0B8X](https://stacks.math.columbia.edu/tag/0B8X)
- [Stacks Project, tag 056V](https://stacks.math.columbia.edu/tag/056V)
- [Stacks Project, tag 0CCF](https://stacks.math.columbia.edu/tag/0CCF)
- [Stacks Project, tag 0CDW](https://stacks.math.columbia.edu/tag/0CDW)
