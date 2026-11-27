# Connected subcomplexes of equiconnected 2-complexes are aspherical

- Hypothesis: #44 Whitehead asphericity conjecture ([file](../../hypotheses/044-whitehead-asphericity-conjecture.md), [Lean](../../formal/H044.lean))
- Date: 2026-11-26
- Status: REJECTED
- Lean: [044-connected-subcomplexes-of-equiconnected-2-complexes-are-asph-try1.lean](044-connected-subcomplexes-of-equiconnected-2-complexes-are-asph-try1.lean)

## Result

Call a space Y **equiconnected** if it has a continuous map μ : Y × Y × [0,1] → Y with
- μ(x,y,0) = x,
- μ(x,y,1) = y,
- μ(x,x,t) = x for every t.

So μ picks a path from x to y that depends continuously on both endpoints, and the path from x to itself is the constant path. Convex sets in normed spaces have such a map: μ(x,y,t) = (1−t)x + ty. So does any uniquely geodesic space whose geodesics depend continuously on their endpoints, such as a CAT(0) space. An equiconnected space is contractible.

**Result.** Let C be a connected CW complex (Hausdorff ambient space) with no cells of dimension above 2. If C is equiconnected, then every connected subcomplex E of C is aspherical: π_n(E, e) = 0 for every n ≥ 2 and every e ∈ E.

## How it follows from the hypothesis

1. **Combing homotopy (`homotopicRel_of_combing`).** Take two continuous maps f, g : Z → Y that agree on a set S. Then H(t,z) = μ(f z, g z, t) is a homotopy from f to g. At every point z of S we have f z = g z, so H(t,z) = μ(f z, f z, t) = f z for all t. The homotopy therefore stays fixed on S, so f and g are homotopic relative to S.
2. **Equiconnected implies aspherical (`aspherical_of_equiconnected`).** An element of π_n(Y,y) is the class of a map from the cube Iⁿ that sends the boundary of the cube to y. Any two such maps agree on that boundary. By step 1 they are homotopic relative to the boundary, so they have the same class. Hence every π_n(Y,y) has at most one element. This works for every n, and in particular for n ≥ 2.
3. **Apply the hypothesis (`main`).** C has dimension at most 2, is connected, and by step 2 is aspherical. Whitehead's conjecture then says every connected subcomplex E of C is aspherical.

## Why the hypothesis is needed

Asphericity does not pass to subspaces in general. E is usually not equiconnected, and the map μ cannot be pulled back to E: the paths μ(x,y,·) between points of E can leave E. So step 2 gives information about C only, and nothing about E.

Equiconnected 2-complexes are contractible. Whether connected subcomplexes of contractible 2-complexes are aspherical is the hard case of Whitehead's question, and it is open. The step from E to "E is aspherical" is exactly the content of the conjecture, which the proof uses only at step 3. Nothing in Mathlib computes higher homotopy groups of a subcomplex, so the conclusion cannot be reached without the hypothesis.

```lean
open Topology Topology.RelCWComplex

/-- An equiconnecting structure: a continuous choice of paths `μ (x, y, ·)` from `x` to `y`,
constant when `x = y`. Convex sets and CAT(0)-type geodesic spaces carry one. -/
def IsEquiconnected (Y : Type*) [TopologicalSpace Y] : Prop :=
  ∃ μ : Y × Y × unitInterval → Y, Continuous μ ∧
    (∀ x y, μ (x, y, 0) = x) ∧ (∀ x y, μ (x, y, 1) = y) ∧ (∀ x t, μ (x, x, t) = x)

/-- Every connected subcomplex of a connected, equiconnected CW complex of dimension
at most 2 is aspherical. -/
def Result : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C],
    (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n)) →
    IsConnected C →
    IsEquiconnected C →
    ∀ E : Subcomplex C, IsConnected E.carrier → IsAsphericalSpace E.carrier
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English summary says exactly what the Lean `Result` says. The complex is connected, sits in a Hausdorff space and has dimension at most 2. Equiconnected is defined the same way in both. The conclusion is π_n(E,e) = 0 for all n ≥ 2 at every basepoint of every connected subcomplex. The summary also says equiconnected spaces are contractible and that this is the "hard case", and both statements are accurate. It claims nothing beyond what the Lean says.
- **From the wild part: no, because Result is a special case of the hypothesis.** The proof shows that equiconnected implies aspherical (steps 1–2 are routine combing homotopies) and then quotes the conjecture once, in step 3. That is plugging a special case into the hypothesis, which the instructions count as a NO. It is also close to a full restatement, not just a special case:
  - Equiconnected implies contractible. In the other direction, contractible ANRs/ARs are equiconnected (Dugundji–Himmelberg).
  - The standard reduction lifts a subcomplex of an aspherical 2-complex to its universal cover, which is a contractible 2-complex. A subcomplex is aspherical exactly when the components of its preimage in that cover are.
  - So, up to point-set fine print, Result is Whitehead's conjecture restricted to contractible 2-complexes. That restriction is the textbook equivalent form of the conjecture. The step from C to E is all of the conjecture's content, and the summary's own "Why the hypothesis is needed" section says the same. There is no new mathematical content.
- **Novelty.** The statement "every subcomplex of a contractible (locally finite) 2-complex is aspherical" is the well-known reduced form of the conjecture. Kawauchi states it explicitly as the reduction target (arXiv 2303.04368). Kawauchi also claims a proof via ribbon sphere-links, but that is a single author's claim, I found no independent check of it, and the problem is generally still treated as open. Calling the hypothesis "equiconnected" instead of "contractible" is only a change of wording. No source I found uses the word "equiconnected" in this setting. Search used: "Whitehead asphericity conjecture reduction to contractible 2-complex subcomplex equiconnected".
- **Verdict:** not worth keeping. It restates the hypothesis.

Sources:
- [Kawauchi, Whitehead aspherical conjecture via ribbon sphere-link (arXiv 2303.04368)](https://arxiv.org/pdf/2303.04368)
- [OCAMI preprint 22_21](https://omu.ac.jp/orp/ocami/assets/22_21.pdf)
- [OCAMI preprint 24-5](https://www.omu.ac.jp/orp/ocami/assets/24-5.pdf)
- [A new approach to Whitehead's asphericity question (arXiv 1203.5348)](https://arxiv.org/pdf/1203.5348)
- [On 2-dimensional aspherical complexes and a problem of J.H.C. Whitehead (Camb. Phil. Soc.)](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/abs/on-2dimensional-aspherical-complexes-and-a-problem-of-j-h-c-whitehead/C0DCBDF7B3FCFDEE64FF59F981DB1B95)
- [Wikipedia: Whitehead conjecture](https://en.wikipedia.org/wiki/Whitehead_conjecture)
