# Connected subcomplexes of a 2-dimensional CW complex that is a retract of a convex set are aspherical

- Hypothesis: #44 Whitehead asphericity conjecture ([file](../../hypotheses/044-whitehead-asphericity-conjecture.md), [Lean](../../formal/H044.lean))
- Date: 2026-12-01
- Status: REJECTED
- Lean: [044-connected-subcomplexes-of-a-2-dimensional-cw-complex-that-is-try2.lean](044-connected-subcomplexes-of-a-2-dimensional-cw-complex-that-is-try2.lean)

## Result
Let X be a real Hausdorff topological vector space. Let C ⊆ X be a nonempty CW complex with no cells of dimension above 2. Suppose C is a retract of some convex set K ⊆ X: we have C ⊆ K and a continuous map r : K → C that fixes every point of C. Then every connected subcomplex E of C is aspherical, meaning π_n(E, e) = 0 for all n ≥ 2 and every basepoint e.

The extra assumptions on C are only that it is nonempty and a retract of a convex set. Nothing is assumed about the connectivity or homotopy groups of C. The setting covers contractible 2-complexes that sit as retracts inside a convex subset of a vector space. Whitehead's question for subcomplexes of contractible 2-complexes is itself open.

## How it follows from the hypothesis
1. **Convex retracts are aspherical.** Take a based map p : Iⁿ → C that sends the boundary of the cube to y. The straight-line homotopy (t, u) ↦ (1 − t)·p(u) + t·y stays inside K because K is convex. Applying r brings it back into C. At t = 0 the map is p and at t = 1 it is the constant map y, because r fixes C. On the boundary of the cube p(u) = y, so the value is r(y) = y for every t. This gives a homotopy rel boundary from p to the constant loop, so every class in π_n(C, y) is trivial (`contr`, `aspherical_of_retract_convex`).
2. **C is connected.** C is nonempty, so K is nonempty, and a nonempty convex set is connected. The map z ↦ r(z) is continuous from K and its image is exactly C, since r fixes C. So C is connected as a continuous image of a connected space.
3. **Apply the hypothesis.** C is a connected, aspherical CW complex of dimension at most 2, so the Whitehead conjecture says every connected subcomplex E is aspherical.

## Why the hypothesis is needed
Steps 1 and 2 only show that C itself is aspherical. Asphericity does not pass to subspaces in general: a disk is contractible, yet its boundary circle is a subcomplex and a 2-sphere sits inside a 3-ball. The conjecture is what turns "C is aspherical" into "every connected subcomplex is aspherical". Without it, the Result would settle the open case of Whitehead's question for subcomplexes of contractible 2-complexes that are retracts of convex sets.

```lean
open Topology Topology.RelCWComplex

/-- If a CW complex `C` of dimension at most 2 in a real Hausdorff topological vector
space is nonempty and is a retract of a convex set `K`, then every connected
subcomplex of `C` is aspherical. -/
def Result : Prop :=
  ∀ (X : Type) [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul ℝ X] [T2Space X] (K C : Set X) [CWComplex C],
    (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n)) →
    C.Nonempty →
    Convex ℝ K → ∀ hCK : C ⊆ K, ∀ r : C(K, C), (∀ x (hx : x ∈ C), r ⟨x, hCK hx⟩ = ⟨x, hx⟩) →
    ∀ E : Subcomplex C, IsConnected E.carrier → IsAsphericalSpace E.carrier
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim matches the Lean `Result` exactly. Both assume: X is a real Hausdorff topological vector space; C is a nonempty CW complex with no cells above dimension 2; C ⊆ K with K convex; and r : K → C is a retraction fixing C. Both conclude that every connected subcomplex is aspherical, with nothing added. The remark that C need not be assumed connected or aspherical is accurate, because the proof derives both.
- **Not from the wild part: the Result is a special case of the Hypothesis.** A retract of a convex set is contractible. So the Result is Whitehead's conjecture restricted to contractible 2-complexes that sit as convex retracts in a topological vector space.
  - Steps 1 and 2 are routine: the straight-line homotopy kills π_n, and C is connected because it is the image of a connected convex set. Their only job is to produce the hypotheses "C is connected and aspherical".
  - The Hypothesis is then applied word for word to C. Nothing new is derived from it.
  - The convex-retract setting only adds packaging. Essentially any contractible 2-complex that embeds nicely in a topological vector space qualifies, so "convex retract" is close to just saying "contractible".
- **Novelty.** Whitehead's question for subcomplexes of contractible (finite) 2-complexes is a standard, well-studied case. Reductions of the general conjecture to this case are known (Howie's work, and Lemma 2.1 in Kawauchi's notes). So this conditional adds nothing.
- **Side note.** Kawauchi's arXiv preprint 2303.04368 claims a proof of the full conjecture. I found nothing showing the community has accepted it. That doesn't change the verdict.
- **Verdict:** not worth keeping.

Sources:
- [Kawauchi, Whitehead aspherical conjecture via ribbon sphere-link (arXiv 2303.04368)](https://arxiv.org/abs/2303.04368v1)
- [OCAMI notes, Kawauchi, reduction to finite subcomplexes of contractible 2-complexes](https://www.omu.ac.jp/orp/ocami/assets/24-5.pdf)
- [OCAMI preprint 22_21](https://omu.ac.jp/orp/ocami/assets/22_21.pdf)
- [Embedding for π₂ of a subcomplex of a finite contractible two-complex, Glasgow Math J.](https://www.cambridge.org/core/journals/glasgow-mathematical-journal/article/an-embedding-for-2-of-a-subcomplex-of-a-finite-contractible-twocomplex/10882E5C00C7FD1EBA33772C2C6637D3)
- [Fisher, Contractible complexes and non-positive immersions (arXiv 2210.02304)](https://arxiv.org/pdf/2210.02304)
- [Injective labeled oriented trees are aspherical (arXiv 1212.1943)](https://arxiv.org/pdf/1212.1943)
- [Wikipedia: Whitehead conjecture](https://en.wikipedia.org/wiki/Whitehead_conjecture)
