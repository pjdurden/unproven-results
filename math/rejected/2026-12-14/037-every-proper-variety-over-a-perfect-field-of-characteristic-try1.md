# Every proper variety over a perfect field of characteristic p has a smooth proper birational model

- Hypothesis: #37 Resolution of singularities in characteristic p ([file](../../hypotheses/037-resolution-of-singularities-in-characteristic-p.md), [Lean](../../formal/H037.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [037-every-proper-variety-over-a-perfect-field-of-characteristic-try1.lean](037-every-proper-variety-over-a-perfect-field-of-characteristic-try1.lean)

## Result
Let `k` be a perfect field of characteristic `p > 0` and let `X` be an integral scheme that is proper over `k`. Then there is a smooth, integral `k`-scheme `Y` that is also proper over `k`, together with a birational `k`-morphism `Y ⟶ X`. In other words, every function field of a complete variety over `k` has a smooth complete model.

## How it follows from the hypothesis
1. Since `X ⟶ Spec k` is proper, it is locally of finite type, quasi-compact and separated. So `X` is a variety over `k` in the sense the hypothesis needs.
2. Apply the hypothesis to `X`. This gives a smooth integral `k`-scheme `Y`, with structure map `sY`, and a proper birational morphism `f : Y ⟶ X` such that `f ≫ sX = sY`.
3. Proper morphisms are closed under composition. Both `f` and `sX` are proper, so `f ≫ sX` is proper. Since `f ≫ sX = sY`, the scheme `Y` is proper over `k`.
4. Putting this together, `Y` is smooth, integral and proper over `k`, and `f` is a birational `k`-morphism onto `X`.

## Why the hypothesis is needed
Without it, no general method in characteristic p gives a smooth model that is also complete. Smooth proper birational models of complete varieties are known only in low dimension: curves, surfaces, and threefolds (Cossart and Piltant). From dimension 4 on, whether every complete variety in characteristic p is birational to a smooth complete one is open. Generic smoothness gives a smooth open piece, but that piece is never complete. Making it complete while keeping it smooth is exactly what resolution provides. In the argument above, properness of `Y` comes entirely from the hypothesis' proper map `f`, combined with properness of `X`.

```lean
open AlgebraicGeometry CategoryTheory

/-- Every proper variety over a perfect field of characteristic `p > 0` admits a
smooth proper birational model, mapping to it by a birational `k`-morphism. -/
def Result : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] (p : ℕ), p.Prime → CharP k p →
    ∀ (X : Scheme.{0}) (sX : X ⟶ Spec (CommRingCat.of k)),
      IsIntegral X → IsProper sX →
      ∃ (Y : Scheme.{0}) (sY : Y ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ X),
        IsIntegral Y ∧ Smooth sY ∧ IsProper sY ∧ f ≫ sX = sY ∧
          IsBirationalMorphism f
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement says what `Result` says and no more. `Result` asks for a smooth, integral `Y` that is proper over `k`, with a birational `k`-morphism to a proper integral `X`, over a perfect field of characteristic `p > 0`. Both the English and the Lean statement leave out that `f` is proper, but that follows anyway (`Y` is proper and `X` is separated). So nothing is hidden.
- **From the wild part: NO. This is just a special case.** `Result` is the hypothesis restricted to proper `X`. The only extra step is that a composition of proper maps is proper. The hypothesis is used directly on the same input and nothing is added to it. So `Result` is a weakened restatement of the open conjecture, and the derivation says nothing new.
- **Is Result itself known or open?** Its truth is open in dimension ≥ 4. Asking for a smooth proper birational model of a proper variety is the standard "birational" form of resolution of singularities. Without resolution, the best known substitute is de Jong's alterations, which are generically finite rather than birational.
- **Novelty: KNOWN.** That resolution gives smooth complete models is a textbook consequence. It is the standard reason resolution matters, for example for defining Kodaira dimension through smooth projective models. Nothing here is new.
- **Unverified claim in the search results.** The search summary said Wikipedia mentions an anonymous, Lean-verified solution of resolution in characteristic p. I did not check this and it is not confirmed. It doesn't affect the verdict.
- **Verdict:** not worth keeping. It is a decorative corollary of the open conjecture.

Search: "smooth proper birational model every variety positive characteristic open problem dimension 4 resolution of singularities implies"

Sources:
- [Resolution of singularities (Wikipedia)](https://en.wikipedia.org/wiki/Resolution_of_singularities)
- [Local uniformization (Wikipedia)](https://en.wikipedia.org/wiki/Local_uniformization)
- [Hacon–Witaszek, relative MMP for fourfolds in positive/mixed characteristic](https://arxiv.org/abs/2009.02631v1)
- [Semi-positivity in positive characteristics](https://arxiv.org/pdf/1208.5391)
- [On the Birational Nature of Lifting](https://arxiv.org/pdf/1202.2942)
