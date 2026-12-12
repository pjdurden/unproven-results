# In a connected aspherical 2-complex, n-cube maps into a connected subcomplex are homotopic rel boundary

- Hypothesis: #44 Whitehead asphericity conjecture ([file](../../hypotheses/044-whitehead-asphericity-conjecture.md), [Lean](../../formal/H044.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [044-in-a-connected-aspherical-2-complex-n-cube-maps-into-a-conne-try1.lean](044-in-a-connected-aspherical-2-complex-n-cube-maps-into-a-conne-try1.lean)

## Result
Let C be a connected CW complex with no cells of dimension above 2, and suppose every homotopy group π_n(C) with n ≥ 2 is trivial at every basepoint. Let E be a subcomplex of C whose underlying set is connected. Fix n ≥ 2 and a point e in E. Take two continuous maps f and g from the n-cube Iⁿ into E that both send the boundary of the cube to e. Then f and g are homotopic inside E, through maps that stay equal to e on the boundary throughout. So any spherical map drawn inside such a subcomplex can be contracted without leaving the subcomplex.

## How it follows from the hypothesis
1. Apply the hypothesis to C, using the dimension bound, connectedness, asphericity and the connected subcomplex E. This gives that `HomotopyGroup (Fin n) E e` is a subsingleton for every n ≥ 2 and every e in E.
2. f and g are generalized loops in E based at e, so each has a class in that homotopy group. The two classes are equal because the group has at most one element.
3. `HomotopyGroup` is the quotient of generalized loops by the relation "homotopic rel the cube boundary". `Quotient.exact` turns the equality of classes back into an actual homotopy between f and g inside E, rel `Cube.boundary (Fin n)`.

## Why the hypothesis is needed
Nothing about C makes its homotopy groups pass down to a subcomplex. After removing cells from C, a map of the n-cube into E may bound in C but not in E. In general the induced map π_n(E) → π_n(C) need not be injective. The only reason C's triviality carries over to E here is Whitehead's claim. For n = 2, the Result applied to the maps of I² that represent π₂(E, e) says exactly that π₂(E, e) is trivial. So the Result settles the open problem for that group, and Mathlib alone cannot prove it.

```lean
open Topology Topology.RelCWComplex

/-- In a connected aspherical CW complex of dimension at most 2, any two maps of the
n-cube (n ≥ 2) into a connected subcomplex that send the cube's boundary to a common
point are homotopic within the subcomplex, relative to the boundary. -/
def Result : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C],
    (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n)) →
    IsConnected C →
    IsAsphericalSpace C →
    ∀ E : Subcomplex C, IsConnected E.carrier →
    ∀ n : ℕ, 2 ≤ n → ∀ e : E.carrier, ∀ f g : GenLoop (Fin n) E.carrier e,
      ContinuousMap.HomotopicRel f.1 g.1 (Cube.boundary (Fin n))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English "Result" section says the same thing as the Lean `Result`. Fix a connected aspherical CW complex C with no cells above dimension 2 and a connected subcomplex E. Then for every n ≥ 2, any point e in E and any two GenLoops f, g in E at e, f and g are homotopic rel `Cube.boundary`. The English claims nothing beyond that.
- **Why FROM_WILD is NO: it's a restatement.** `HomotopyGroup (Fin n) E e` is defined as the quotient of `GenLoop` by "homotopic rel boundary". Saying that quotient is a `Subsingleton` is exactly saying any two GenLoops are homotopic rel boundary. So `Result` is `Hypothesis` with that definition unfolded, and the proof is one `Quotient.exact`. That's also what the submission's own step 3 does. Even the English write-up admits it ("the Result … says exactly that π₂(E, e) is trivial"). The hypothesis isn't used to reach anything new; Result is the conjecture itself, just rewritten.
- **No content beyond the conjecture.** The Result doesn't reach anything the conjecture's own statement doesn't already say: it's restricted to the same class of complexes and gives the same conclusion. The "If true" line in the hypothesis mentions the Bestvina–Brady link to Eilenberg–Ganea, but the Result doesn't touch it. For connected 2-complexes, asphericity already reduces to π₂ = 0, so the n ≥ 3 cases add nothing either.
- **Novelty.** This is Whitehead's 1941 asphericity conjecture word for word. Known partial results: Gersten proved that a finite connected subcomplex of an aspherical 2-complex is aspherical exactly when its fundamental group has cohomological dimension 2. The conjecture is also proved when the subcomplex has only one 2-cell, or when π₁(K) is finite, abelian, or free. Kawauchi's preprint (arXiv 2303.04368, v2 2024) claims a full proof via ribbon sphere-links, but I found nothing showing the community accepts it. Searched: "Whitehead asphericity conjecture subcomplex aspherical 2-complex pi_2 trivial".
- **Verdict:** Not worth keeping. It's a definitional restatement of the conjecture.

Sources:
- [Whitehead conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Whitehead_conjecture)
- [Kawauchi, Whitehead aspherical conjecture via ribbon sphere-link (arXiv)](https://arxiv.org/abs/2303.04368v1)
- [Gersten-related: On 2-dimensional aspherical complexes and a problem of J.H.C. Whitehead (Camb. Phil. Soc.)](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/abs/on-2dimensional-aspherical-complexes-and-a-problem-of-j-h-c-whitehead/C0DCBDF7B3FCFDEE64FF59F981DB1B95)
- [An embedding for π₂ of a subcomplex of a finite contractible two-complex (Glasgow Math. J.)](https://www.cambridge.org/core/journals/glasgow-mathematical-journal/article/an-embedding-for-2-of-a-subcomplex-of-a-finite-contractible-twocomplex/10882E5C00C7FD1EBA33772C2C6637D3)
- [Large Random Simplicial Complexes II (arXiv 1509.04837)](https://arxiv.org/pdf/1509.04837)
