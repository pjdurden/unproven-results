# Connected subcomplexes of contractible 2-dimensional CW complexes are aspherical

- Hypothesis: #44 Whitehead asphericity conjecture ([file](../../hypotheses/044-whitehead-asphericity-conjecture.md), [Lean](../../formal/H044.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [044-connected-subcomplexes-of-contractible-2-dimensional-cw-comp-try1.lean](044-connected-subcomplexes-of-contractible-2-dimensional-cw-comp-try1.lean)

## Result

Call a space *strongly contractible* if it is nonempty and, for every point y, there is a homotopy from the identity to the constant map at y that keeps y fixed the whole time. Examples are convex sets, cones, and well-pointed contractible spaces such as contractible CW complexes, including the dunce hat and Bing's house.

Result: let C be a CW complex of dimension at most 2 in a Hausdorff space, and suppose C is strongly contractible. Then every connected subcomplex E of C is aspherical: for all n ≥ 2 and every basepoint in E, the homotopy group π_n(E) is trivial.

The Result does not assume that C is connected or aspherical. Both facts have to be derived from the contraction.

## How it follows from the hypothesis

1. **Contraction gives path-connectedness.** For each x, the map t ↦ H(t, x) is a path from x to y. Joining any two points through y makes C a path-connected space, so it is a connected space. By `isConnected_iff_connectedSpace`, C is a connected subset of X.
2. **A based contraction kills generalized loops rel boundary.** Take a generalized loop p : I^n → C that sends the boundary of the cube to y. Then (t, z) ↦ H(t, p z) is a homotopy from p to the constant loop at y. It stays fixed on the boundary because H(t, y) = y for all t.
3. **All homotopy groups vanish.** Two generalized loops are both homotopic rel boundary to the constant loop, so by symmetry and transitivity they are homotopic to each other. Every class in `HomotopyGroup (Fin n) C y` is therefore equal to every other, so the group is a subsingleton. This holds at every basepoint, so C is aspherical.
4. **Apply the hypothesis.** C has no cells above dimension 2, is connected (step 1) and is aspherical (step 3). Whitehead's conjecture then says every connected subcomplex E is aspherical.

## Why the hypothesis is needed

Contractible 2-complexes are where Whitehead's question is hardest. Deleting 2-cells from a contractible 2-complex such as the dunce hat or Bing's house can leave a space whose π_2 nobody knows how to control in general. No standard argument shows that such subcomplexes are aspherical. Asphericity of every such E is exactly the statement that removing cells never creates a spherical class.

In the Lean proof, all the topology about the ambient complex (steps 1 to 3) is proved from scratch. The asphericity of the subcomplex comes only from the hypothesis. Mathlib has no tools for computing higher homotopy groups of subcomplexes, so there is no other way to get it.

```lean
open Topology Topology.RelCWComplex

/-- `Y` is nonempty and contracts onto each of its points by a homotopy fixing that point. -/
def StronglyContractible (Y : Type*) [TopologicalSpace Y] : Prop :=
  Nonempty Y ∧ ∀ y : Y, ∃ H : C(unitInterval × Y, Y),
    (∀ x, H (0, x) = x) ∧ (∀ x, H (1, x) = y) ∧ ∀ t, H (t, y) = y

/-- Every connected subcomplex of a strongly contractible CW complex of dimension
at most 2 is aspherical. -/
def Result : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C],
    (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n)) →
    StronglyContractible C →
    ∀ E : Subcomplex C, IsConnected E.carrier → IsAsphericalSpace E.carrier
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English body states what Result says. It defines strongly contractible, puts no limit on dimension above 2, requires a Hausdorff ambient space, and concludes that every connected subcomplex is aspherical. The title says "contractible", not "strongly contractible". That is slightly loose, but for CW complexes (which are well-pointed) the two notions agree, so the English claims nothing beyond Result.
- **FROM_WILD.** Result is the Hypothesis restricted to contractible 2-complexes. Steps 1–3 are routine: contractible implies connected and aspherical. Step 4 then applies the conjecture directly. That makes Result a special case of the Hypothesis, which is grounds for NO. The proof uses only that contractible complexes satisfy the conjecture's premises. The open part is assumed outright, not used in any non-trivial way. The write-up says this is where the conjecture is "hardest", which is true but does not change the logic. Restricting to contractible C is the standard known reduction (see below), not a new consequence.
- **NOVELTY.** The contractible case is the classical formulation of Whitehead's question. Howie (1983, not 1954 as one search snippet says) reduced the conjecture to counterexamples K ⊂ L with L contractible: either L finite and K = L minus one 2-cell, or an infinite case. Luft (1996) showed the finite type implies the infinite one. Bogley (1990) studies exactly "subcomplexes of finite contractible two-complexes". So Result is a known, still-open special case that is known to be equivalent to the full conjecture. It is not a new statement. Kawauchi's preprint claiming a proof (arXiv 2303.04368) is unverified and does not change this.
- Searched: "Whitehead asphericity conjecture Howie reduction subcomplex contractible 2-complex".
- Sources:
  - [arXiv 2210.02304 (Fisher, Contractible complexes and non-positive immersions)](https://arxiv.org/pdf/2210.02304)
  - [arXiv 2612.00596](https://arxiv.org/pdf/2612.00596)
  - [arXiv 1203.5348](https://arxiv.org/pdf/1203.5348)
  - [Bogley, Glasgow Math. J.](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/10882E5C00C7FD1EBA33772C2C6637D3/S0017089500008430a.pdf/an-embedding-for-p2-of-a-subcomplex-of-a-finite-contractible-two-complex.pdf)
  - [arXiv 2303.04368](https://arxiv.org/pdf/2303.04368v1)
  - [Wikipedia: Whitehead conjecture](https://en.wikipedia.org/wiki/Whitehead_conjecture)
- **Verdict: not worth keeping.** It restates a known special case and adds no new consequence.
