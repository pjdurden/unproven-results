# Every subcomplex of a connected aspherical 2-complex is aspherical, connected or not

- Hypothesis: #44 Whitehead asphericity conjecture ([file](../../hypotheses/044-whitehead-asphericity-conjecture.md), [Lean](../../formal/H044.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [044-every-subcomplex-of-a-connected-aspherical-2-complex-is-asph-try2.lean](044-every-subcomplex-of-a-connected-aspherical-2-complex-is-asph-try2.lean)

## Result

Let C be a connected CW complex of dimension at most 2, and suppose C is aspherical: every homotopy group π_n with n ≥ 2 is trivial at every basepoint. Then every subcomplex E of C is aspherical. E does not have to be connected. The higher homotopy groups π_n(E, y) vanish at every point y of E, however E splits into pieces.

## How it follows from the hypothesis

1. **Open cells are connected.** An open cell is the image of the open unit ball under its characteristic map. The ball is convex, so it is preconnected, and the map is continuous on the closed ball. So each open cell is preconnected (`wild_isPreconnected_openCell`).
2. **A subcomplex is the union of its open cells.** Each open cell of E lies in E (`wild_union`, `wild_exists_cell`, `wild_openCell_subset`).
3. **Components are closed.** Fix y ∈ E and let K be the connected component of y inside E. E is closed, so the closure of K is a preconnected subset of E that contains y. So the closure lies in K, and K is closed (`wild_isClosed_component`).
4. **The component is a subcomplex.** Suppose a point of K lies in an open cell of E. That cell is preconnected, so the whole cell lies in K. So K is the union of the open cells of E that it contains. With step 3, this makes K a connected subcomplex of C (`componentSub`, `componentSub_isConnected`).
5. **Apply the hypothesis.** C is a connected aspherical complex of dimension at most 2, and K is a connected subcomplex. Whitehead's conjecture then says K is aspherical.
6. **Spheres in E stay inside K.** Take an n-dimensional loop in E based at y. Its image is preconnected and contains y, so it lies in K (`hland`, `lift`).
7. **Conclude.** Lift two loops in E to K. Step 5 gives a homotopy between them rel boundary in K, and pushing it into E shows they are homotopic in E. So π_n(E, y) is a subsingleton (`subsingleton_of_component`).

## Why the hypothesis is needed

When E is connected, the Result says exactly that E is aspherical, which is Whitehead's open conjecture. So proving the Result without the hypothesis would settle the conjecture; `reverse` checks this direction. The only source of asphericity for the pieces of E is the hypothesis, used in step 5 on the component subcomplex from step 4. The other steps add new topological content. Components of subcomplexes are again subcomplexes, and higher homotopy at a point only sees that point's component. Together these let the Result drop the connectivity assumption on E.

```lean
open Topology Topology.RelCWComplex

/-- In a connected aspherical CW complex of dimension at most 2, every subcomplex,
connected or not, is aspherical at every one of its points. -/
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
NOTES:
- **Match.** The English claim says the same thing as `Result`: C is connected, has dimension at most 2 and is aspherical, and then every subcomplex E, connected or not, has trivial π_n(E, y) for all n ≥ 2 and every y in E. It claims nothing extra. The empty subcomplex makes the statement vacuously true, which is harmless. One small point: the Lean Hypothesis requires C to be connected and Wikipedia's statement doesn't, but the Result uses the same assumption, so this doesn't affect the match.
- **From the wild part: NO, because the Result is just a restatement.** Dropping "connected" from the Hypothesis adds no mathematics. For n ≥ 2, π_n(E, y) only depends on the path component of y, since a sphere has a connected image. Showing that a connected component of a CW subcomplex is again a subcomplex is routine bookkeeping. So the Result and the Hypothesis are equivalent: setting E connected in the Result gives back the Hypothesis exactly. The writeup's own "reverse" check says the same thing. The hypothesis does real work, but only because the Result is the conjecture with a convention changed. The textbook form of Whitehead's conjecture already reads "every subcomplex of an aspherical 2-complex is aspherical", where a disconnected space counts as aspherical when each component is. The extension to disconnected subcomplexes is already part of the standard statement. It is a cosmetic generalisation, and it doesn't give anything new conditional on the conjecture (unlike, say, the Bestvina–Brady link to Eilenberg–Ganea). The Lean steps (open cells are preconnected, components are closed, `componentSub`) are useful Mathlib-style lemmas about CW complexes, but they are not a new mathematical result.
- **Novelty: KNOWN.** Reducing to components is standard in the literature. For example, Kawauchi passes to the universal cover and checks each connected component of the lifted subcomplex. Gersten's survey and the Cambridge PCPS paper state the conjecture for subcomplexes in general. Side note: Kawauchi has an arXiv preprint (2303.04368, v2 2024) claiming a full proof. I couldn't find an independent check of it, so "open" is still the safe status.
- **Search:** "Whitehead asphericity conjecture subcomplex aspherical each component connected 2-complex".
- **Verdict:** not worth keeping as a result, because it is the hypothesis restated. The CW-complex component lemmas could be kept as infrastructure.

Sources:
- [Wikipedia: Whitehead conjecture](https://en.wikipedia.org/wiki/Whitehead_conjecture)
- [Kawauchi, arXiv:2303.04368](https://arxiv.org/abs/2303.04368v1)
- [Cambridge PCPS: On 2-dimensional aspherical complexes and a problem of J.H.C. Whitehead](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/abs/on-2dimensional-aspherical-complexes-and-a-problem-of-j-h-c-whitehead/C0DCBDF7B3FCFDEE64FF59F981DB1B95)
- [A new approach to Whitehead's asphericity question, arXiv:1203.5348](https://arxiv.org/pdf/1203.5348)
- [Asphericity for certain groups of cohomological dimension 2, arXiv:1501.06875](https://arxiv.org/pdf/1501.06875)
