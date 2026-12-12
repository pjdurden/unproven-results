# Retracts of connected subcomplexes of aspherical 2-complexes are aspherical

- Hypothesis: #44 Whitehead asphericity conjecture ([file](../../hypotheses/044-whitehead-asphericity-conjecture.md), [Lean](../../formal/H044.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [044-retracts-of-connected-subcomplexes-of-aspherical-2-complexes-try2.lean](044-retracts-of-connected-subcomplexes-of-aspherical-2-complexes-try2.lean)

## Result
Let C be a connected aspherical CW complex with no cells of dimension above 2, and let E be a connected subcomplex of C. Let Y be any topological space that is a retract of E, meaning there are continuous maps i : Y → E and r : E → Y with r ∘ i = id_Y. Then Y is aspherical: π_n(Y, y) is trivial for every n ≥ 2 and every basepoint y.

Y does not have to be a CW complex, a subcomplex, connected, or Hausdorff. The conclusion covers every space that sits inside a connected subcomplex as a retract, and most of these spaces are not subcomplexes of anything relevant.

## How it follows from the hypothesis
1. Fix n ≥ 2 and y in Y, and take two generalized loops f, g in Y based at y. These are maps of the n-cube that send the boundary to y.
2. Composing with i gives i ∘ f and i ∘ g. These are generalized loops in E based at i(y), because i sends y to i(y) on the boundary (helper `loopComp`).
3. The hypothesis, applied to C and E, says E is aspherical. So π_n(E, i(y)) is a subsingleton, and the classes of i ∘ f and i ∘ g are equal.
4. `Quotient.exact` turns that equality into a homotopy H from i ∘ f to i ∘ g in E, relative to the cube boundary.
5. Composing H with r gives a homotopy rel boundary from r ∘ i ∘ f to r ∘ i ∘ g in Y.
6. Since r ∘ i = id, these maps are just f and g. So f and g are homotopic rel boundary, which means they have the same class in π_n(Y, y). Any two elements of π_n(Y, y) are therefore equal.

## Why the hypothesis is needed
Every connected subcomplex E is a retract of itself (take i = r = id). So the Result contains the full conjecture, and the converse is proved below as `reverse`. A proof of the Result that did not use the hypothesis would settle Whitehead's open asphericity conjecture. The Result also says more than the conjecture: it covers spaces that are not subcomplexes. The work in the proof is moving the triviality of π_n from E to Y, by pushing loops forward along i and pulling homotopies back along r.

```lean
open Topology Topology.RelCWComplex

/-- Any space that is a retract of a connected subcomplex of a connected aspherical
CW complex of dimension at most 2 is aspherical. -/
def Result : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C],
    (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n)) →
    IsConnected C →
    IsAsphericalSpace C →
    ∀ E : Subcomplex C, IsConnected E.carrier →
    ∀ (Y : Type) [TopologicalSpace Y] (i : C(Y, E.carrier)) (r : C(E.carrier, Y)),
      (∀ y, r (i y) = y) → IsAsphericalSpace Y
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English text says the same thing as `Result`. There are continuous maps i : Y → E and r : E → Y with r ∘ i = id. C is connected, aspherical and has dimension at most 2, and E is a connected subcomplex. The conclusion is that π_n(Y, y) is trivial for every n ≥ 2 and every y. The note that Y need not be CW, connected or Hausdorff is accurate: `Result` puts no conditions on Y. "No cells above dimension 2" matches the Lean `IsEmpty (cell C n)` for n > 2. The English also mentions a `reverse` direction, but that is a side remark and adds nothing to what is claimed. I found no mismatch.
- **From wild: no.** This is the hypothesis restated, plus one textbook fact: a retract of an aspherical space is aspherical. If r ∘ i = id, then π_n(Y) → π_n(E) → π_n(Y) is the identity, so π_n(Y) is a retract of π_n(E), which is 0. The proof uses the hypothesis exactly once, to get "E is aspherical" directly. Everything after that is functoriality of homotopy groups and would hold for any aspherical space E. Nothing about 2-complexes, subcomplexes or Whitehead's conjecture is used beyond that one step. The submission says the Result "says more than the conjecture" because Y need not be a subcomplex. That extra generality comes from the retract argument, not from the conjecture. The Result is equivalent to the Hypothesis (take i = r = id one way, and the retract fact the other way), so it is a trivial reformulation, not a consequence. Not worth keeping.
- **Novelty.** "Retracts of aspherical spaces are aspherical" is a standard exercise: homotopy groups are functors, and a retract of the trivial group is trivial. The same retract argument for homotopy groups appears in the Bestvina–Brady literature. I searched for "retract of aspherical space is aspherical homotopy groups retract". No source states it word for word, but it is folklore and follows in one line from functoriality. Joining it to Whitehead's conjecture creates no new mathematics.

Sources:
- [Aspherical space (Wikipedia)](https://en.wikipedia.org/wiki/Aspherical_space)
- [The cohomology of Bestvina–Brady groups, arXiv:0711.5018](https://arxiv.org/pdf/0711.5018)
- [Aspherical manifolds, relative hyperbolicity, simplicial volume and assembly maps, arXiv:math/0509504](https://arxiv.org/pdf/math/0509504)
- [Whitehead conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Whitehead_conjecture)
