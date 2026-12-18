# Every subcomplex of a connected aspherical 2-complex is aspherical, whether or not it is connected

- Hypothesis: #44 Whitehead asphericity conjecture ([file](../../hypotheses/044-whitehead-asphericity-conjecture.md), [Lean](../../formal/H044.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [044-every-subcomplex-of-a-connected-aspherical-2-complex-is-asph-try2.lean](044-every-subcomplex-of-a-connected-aspherical-2-complex-is-asph-try2.lean)

## Result
Let C be a connected, aspherical CW complex with no cells above dimension 2. Then every subcomplex E of C is aspherical: π_n(E, y) is trivial for every n ≥ 2 and every basepoint y in E. E does not have to be connected. The hypothesis only covers connected subcomplexes. To apply it to a general E, one would have to treat each component of E separately and already know that each component is a subcomplex. Result needs neither.

## How it follows from the hypothesis
1. Fix a subcomplex E, a dimension n ≥ 2 and a point y of E. Let K be the connected component of y inside E.
2. K is closed in X. The closure of K is connected, contains y, and lies in E because E is closed. So the closure of K is contained in K.
3. Each open cell is the continuous image of an open ball, so it is connected. An open cell of E that meets K therefore lies entirely inside K. E is the union of its open cells, so K is the union of the open cells of E that it contains. This makes K a subcomplex of C, indexed by the cells of E whose open cell lies in K.
4. K is a connected subcomplex of the connected aspherical 2-complex C. The hypothesis applies to K, so π_n(K, y) is trivial.
5. Take any generalized n-loop γ in E based at y. The cube I^n is connected, so the image of γ is connected. That image contains y, because the boundary of the cube maps to y, and it lies in E. So γ factors through K. By step 4, any two such loops are homotopic rel boundary inside K. Pushing that homotopy forward along the inclusion K → E gives a homotopy in E. So π_n(E, y) is trivial.

## Why the hypothesis is needed
Result contains the hypothesis as a special case: restrict it to connected E (theorem `reverse`). So proving Result outright would settle Whitehead's asphericity conjecture, which is open. The hypothesis is used once, in step 4, on the component subcomplex K built in steps 1 to 3. Step 5 is the topological argument that carries asphericity from each component to the whole of E.

```lean
open Topology Topology.RelCWComplex

/-- Every subcomplex (connected or not) of a connected aspherical CW complex of
dimension at most 2 is aspherical. -/
def Result : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C],
    (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n)) →
    IsConnected C →
    IsAsphericalSpace C →
    ∀ E : Subcomplex C, IsAsphericalSpace E.carrier
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: The English claim and the Lean `Result` agree: every subcomplex E, connected or not, of a connected aspherical CW complex of dimension at most 2 has trivial π_n(E, y) for all n ≥ 2 and every y in E. It adds nothing beyond that.

FROM_WILD is NO because Result is the Hypothesis plus a routine bookkeeping step.
- **Why the extra step is standard:** A connected component of a CW complex is a subcomplex. The homotopy groups π_n(E, y) only see the path component containing y, because a map from the cube lands in one component.
- **What this does to the "dropped" assumption:** The connectedness condition in the Hypothesis is a convention. Under its usual reading, the conjecture is that "subcomplexes of aspherical 2-complexes are aspherical."
- **How the Hypothesis is used:** Steps 1–3 and 5 of the argument contain no new mathematics. Step 4 applies the Hypothesis once, to the component K.
- **Equivalence:** The `reverse` theorem shows Result implies the Hypothesis, and the argument above gives the other direction. So Result is a restatement of the conjecture, not a new consequence of it. A real consequence of the conjecture would be something like the Bestvina–Brady result connecting it to Eilenberg–Ganea.

Not worth keeping.

On novelty: the statement is the Whitehead conjecture itself. One thing to know for the open/closed bookkeeping is that Kawauchi posted a 2023 preprint claiming a proof for all aspherical 2-complexes. As far as I found, the community has not accepted it, and later sources still call the conjecture open.

Sources:
- [Wikipedia: Whitehead conjecture](https://en.wikipedia.org/wiki/Whitehead_conjecture)
- [Kawauchi, arXiv 2303.04368](https://arxiv.org/abs/2303.04368v1)
- [Luft, Camb. Phil. Soc.](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/abs/on-2dimensional-aspherical-complexes-and-a-problem-of-j-h-c-whitehead/C0DCBDF7B3FCFDEE64FF59F981DB1B95)
- [arXiv 2105.00281](https://arxiv.org/pdf/2105.00281)
- [arXiv 1509.04837](https://arxiv.org/pdf/1509.04837)
- [arXiv 1203.5348](https://arxiv.org/pdf/1203.5348)
