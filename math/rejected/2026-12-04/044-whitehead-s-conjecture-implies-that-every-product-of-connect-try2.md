# Whitehead's conjecture implies that every product of connected subcomplexes of a 2-dimensional aspherical complex is aspherical

- Hypothesis: #44 Whitehead asphericity conjecture ([file](../../hypotheses/044-whitehead-asphericity-conjecture.md), [Lean](../../formal/H044.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [044-whitehead-s-conjecture-implies-that-every-product-of-connect-try2.lean](044-whitehead-s-conjecture-implies-that-every-product-of-connect-try2.lean)

## Result
Let C be a connected, aspherical CW complex with no cells above dimension 2, sitting inside a Hausdorff space. Take any family (E_i), i ∈ ι, of connected subcomplexes of C. The index type ι can be anything, including an infinite type. Then the product space ∏_i E_i is aspherical: π_n(∏ E_i, z) is trivial for every n ≥ 2 and every basepoint z.

The product is usually not a 2-dimensional complex. Its dimension can be high or infinite, and it need not be a subcomplex of any 2-dimensional complex. So the hypothesis cannot be applied to it directly.

## How it follows from the hypothesis
1. **Asphericity in terms of loops.** For any space Y and point y, π_N(Y, y) is trivial exactly when every generalized loop p : I^N → Y that sends the boundary of the cube to y is homotopic to the constant map rel the boundary (`loop_null_of_subsingleton`, `subsingleton_of_null`).
2. **Each factor is aspherical.** Fix i. E_i is a connected subcomplex of C, so the hypothesis says E_i is aspherical.
3. **Split the loop into coordinates.** A generalized loop p in ∏ E_i based at z gives, for each i, a loop eval_i ∘ p in E_i based at z_i. By steps 1 and 2, each of these loops has a null-homotopy H_i rel the boundary.
4. **Recombine.** The product homotopy ∏_i H_i (`ContinuousMap.HomotopyRel.pi`) is a homotopy rel the boundary from (eval_i ∘ p)_i = p to (const z_i)_i = const z. Both equalities are checked pointwise.
5. **Conclude.** By step 1, π_n(∏ E_i, z) is trivial for every n ≥ 2 (`pi_null`), which proves the Result.

## Why the hypothesis is needed
The only fact used about the factors E_i is that each one is aspherical, and nothing else in the setup provides that. Whether a subcomplex of an aspherical 2-complex must be aspherical is exactly Whitehead's open conjecture. When ι is a single point, the Result already says the subcomplex itself is aspherical, once a one-factor product is identified with its factor. So the Result is at least as strong as the conjecture and cannot be proved without input of that strength. The product step then extends this to spaces of arbitrary dimension, which the hypothesis does not cover.

```lean
open Topology Topology.RelCWComplex

/-- If Whitehead's conjecture holds: in a connected aspherical CW complex of dimension at
most 2, any product (finite or infinite) of connected subcomplexes is aspherical. -/
def Result : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C],
    (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n)) →
    IsConnected C → IsAsphericalSpace C →
    ∀ (ι : Type) (E : ι → Subcomplex C), (∀ i, IsConnected (E i).carrier) →
      IsAsphericalSpace (∀ i, ↥(E i).carrier)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match:** The English matches the Lean Result. Both are about any index type ι, any family of connected subcomplexes of a connected aspherical CW complex C with no cells above dimension 2, and say that π_n of the product is trivial for all n ≥ 2 at every basepoint. The English adds nothing beyond that.
- **From wild:** The only use of the hypothesis is to apply it to each factor E_i separately. Everything after that is the textbook fact that π_n(∏X_i) ≅ ∏π_n(X_i) for the product topology: a map from a sphere or cube into a product is just a tuple of coordinate maps, and so is a homotopy. That gives asphericity right away. The writeup itself says that taking ι to be a single point gives back the conjecture. So the Result is the hypothesis plus a standard lemma about products, which makes it a restatement or trivial extension, not a real consequence. The "arbitrary dimension" framing is cosmetic. Nothing about high-dimensional complexes is used beyond the product lemma. The real known consequence of the conjecture, the Bestvina–Brady link to Eilenberg–Ganea, is not touched. Not worth keeping.
- **Novelty:** That products of aspherical spaces are aspherical, by π_n of a product being the product of the π_n, is standard, and the infinite case follows from the same argument. The search found the finite case stated directly in the literature. It did not find a source that states the infinite case on its own.
- **Searches:** "homotopy groups of arbitrary product of spaces is product of homotopy groups aspherical"
  - [Homotopy of torus (topospaces wiki)](https://topospaces.subwiki.org/wiki/Homotopy_of_torus): states that the homotopy group of a product is the product of the homotopy groups.
  - [arXiv 1806.03447](https://arxiv.org/pdf/1806.03447): treats finite products of aspherical manifolds as aspherical.
  - [arXiv 2609.04440](https://arxiv.org/pdf/2609.04440): states that if Y₁ and Y₂ are aspherical, so is Y₁ × Y₂.
  - [arXiv 2204.03751](https://arxiv.org/pdf/2204.03751): related lemma about infinite families of aspherical spaces, in a different setting.
  - [Survey on aspherical manifolds, arXiv 0902.2480](https://arxiv.org/pdf/0902.2480)
  - Background on the conjecture: [Whitehead conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Whitehead_conjecture)
