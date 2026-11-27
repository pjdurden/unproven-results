# Retracts of products of two connected subcomplexes of aspherical 2-complexes are aspherical

- Hypothesis: #44 Whitehead asphericity conjecture ([file](../../hypotheses/044-whitehead-asphericity-conjecture.md), [Lean](../../formal/H044.lean))
- Date: 2026-11-26
- Status: REJECTED
- Lean: [044-retracts-of-products-of-two-connected-subcomplexes-of-aspher-try2.lean](044-retracts-of-products-of-two-connected-subcomplexes-of-aspher-try2.lean)

## Result
Take two connected CW complexes C₁ and C₂. Each sits in a Hausdorff space, has dimension at most 2 and is aspherical. Take connected subcomplexes E₁ ⊆ C₁ and E₂ ⊆ C₂. Then every retract Y of the product E₁ × E₂ is aspherical, meaning π_n(Y, y) = 0 for all n ≥ 2 and every basepoint y. "Retract" here means there are continuous maps i : Y → E₁ × E₂ and r : E₁ × E₂ → Y with r ∘ i = id.

The product E₁ × E₂ can have dimension up to 4, and its retracts need not carry any CW structure. So the hypothesis, which only talks about 2-dimensional complexes, is pushed to a much larger class of spaces.

## How it follows from the hypothesis
1. Apply the hypothesis to (C₁, E₁) and to (C₂, E₂). Both E₁ and E₂ are aspherical.
2. Pushing a loop forward (`loopMap`): composing an n-loop p in Y at y (a map Iⁿ → Y sending the boundary of the cube to y) with a continuous map g gives an n-loop in the target at g(y).
3. Take n ≥ 2 and two n-loops p, q in Y at y. Write f₁ = pr₁ ∘ i and f₂ = pr₂ ∘ i. The homotopy group of E₁ at f₁(y) is a subsingleton, so the pushed-forward loops f₁∘p and f₁∘q are homotopic relative to the boundary of the cube. Call the homotopy F. In the same way there is a homotopy G between f₂∘p and f₂∘q in E₂.
4. Put F and G together into one homotopy F × G between the paired maps (f₁∘p, f₂∘p) and (f₁∘q, f₂∘q), still relative to the boundary. Then compose with r.
5. Since r(f₁ x, f₂ x) = r(i x) = x, the ends of this homotopy are exactly p and q. So p and q are equal in π_n(Y, y), and π_n(Y, y) is trivial.
6. Converse: take C₁ = C₂, E₁ = E₂ = E, Y = E, i the diagonal map and r the first projection. Result then gives back the hypothesis, so the two statements are equivalent.

## Why the hypothesis is needed
Without the hypothesis, nothing makes even E₁ aspherical, and asking whether subcomplexes of aspherical 2-complexes are aspherical is exactly Whitehead's open problem. Steps 2 to 5 are formal: homotopies relative to the boundary pass through products and through composition with continuous maps. All the real content comes from step 1. The converse (step 6) shows Result is exactly as strong as the conjecture, so proving it outright would settle the conjecture.

```lean
open Topology Topology.RelCWComplex

/-- Every retract of a product `E₁ × E₂` of connected subcomplexes of connected, aspherical
CW complexes of dimension at most 2 is aspherical. -/
def Result : Prop :=
  ∀ (X₁ X₂ : Type) [TopologicalSpace X₁] [T2Space X₁] [TopologicalSpace X₂] [T2Space X₂]
    (C₁ : Set X₁) (C₂ : Set X₂) [CWComplex C₁] [CWComplex C₂],
    (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C₁ n)) →
    (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C₂ n)) →
    IsConnected C₁ → IsConnected C₂ →
    IsAsphericalSpace C₁ → IsAsphericalSpace C₂ →
    ∀ (E₁ : Subcomplex C₁) (E₂ : Subcomplex C₂),
      IsConnected E₁.carrier → IsConnected E₂.carrier →
      ∀ (Y : Type) [TopologicalSpace Y] (i : C(Y, E₁.carrier × E₂.carrier))
        (r : C(E₁.carrier × E₂.carrier, Y)), (∀ y, r (i y) = y) → IsAsphericalSpace Y
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match:** The English statement says the same thing as the Lean `Result`. Both have two connected CW complexes C₁ and C₂ in Hausdorff spaces, each of dimension at most 2 and aspherical, with connected subcomplexes E₁ and E₂. Both say every retract Y of E₁ × E₂ (continuous i and r with r ∘ i = id) has π_n(Y, y) trivial for all n ≥ 2 and every basepoint y. The English does not claim more than the Lean. Its remarks about the product having dimension up to 4 and retracts having no CW structure are commentary, not part of the claim.
- **From the wild part:** The hypothesis does real work only in step 1, where it makes E₁ and E₂ aspherical. Steps 2 to 5 just reprove two standard facts:
  - π_n(A × B) ≅ π_n(A) × π_n(B), so a product of aspherical spaces is aspherical.
  - The homotopy groups of a retract are direct summands of the bigger space's groups (r_* ∘ i_* = id), so asphericity passes to retracts.
  
  So the Result is "the Whitehead conjecture plus textbook closure properties". Step 6 admits the two statements are equivalent, and setting E₁ = E₂ = E with the diagonal map and a projection gives back the hypothesis exactly. That makes the Result the conjecture in disguise, a dressed-up restatement with nothing new behind it. It fails the "restatement or special case / hypothesis only used in an instantiated way" test. The 4-dimensional product and the non-CW retracts look like a stronger statement but add nothing. Not worth keeping.
- **Novelty:** Both closure properties are standard homotopy theory. Hatcher's *Algebraic Topology* (Prop. 4.2 for products; retracts by functoriality) and the Wikipedia and topospaces pages on aspherical spaces cover this territory. My one search found no source stating the retract fact in so many words, so I'm relying on the standard theory for it. Combining these facts with Whitehead's conjecture gives nothing new.
- **Search:** "retract of aspherical space is aspherical; product of aspherical spaces aspherical".

Sources:
- [Aspherical space – Wikipedia](https://en.wikipedia.org/wiki/Aspherical_space)
- [Aspherical space – topospaces subwiki](https://topospaces.subwiki.org/wiki/Aspherical_space)
- [Whitehead conjecture – Wikipedia](https://en.wikipedia.org/wiki/Whitehead_conjecture)
