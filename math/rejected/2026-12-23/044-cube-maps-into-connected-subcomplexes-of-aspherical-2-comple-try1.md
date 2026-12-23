# Cube maps into connected subcomplexes of aspherical 2-complexes are homotopic rel boundary

- Hypothesis: #44 Whitehead asphericity conjecture ([file](../../hypotheses/044-whitehead-asphericity-conjecture.md), [Lean](../../formal/H044.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [044-cube-maps-into-connected-subcomplexes-of-aspherical-2-comple-try1.lean](044-cube-maps-into-connected-subcomplexes-of-aspherical-2-comple-try1.lean)

## Result
Let `C` be a connected aspherical CW complex of dimension at most 2, and let `E` be a connected subcomplex. Fix `n ≥ 2` and a point `e` of `E`. Take any two continuous maps `f, g : [0,1]^n → E` that send the whole boundary of the cube to `e`. Then `f` and `g` are homotopic relative to the boundary of the cube. In particular, every such map can be deformed rel boundary to the constant map.

## How it follows from the hypothesis
1. Take the data `X, C, E, n, e, f, g` together with the boundary conditions `hf` and `hg`.
2. Apply the hypothesis to `C` and `E`. This gives that `π_n(E, e)` is a subsingleton.
3. The boundary conditions make `f` and `g` generalized loops, that is, elements of `GenLoop (Fin n) E e`. Their classes `[f]` and `[g]` lie in `HomotopyGroup (Fin n) E e`. This group is defined as the quotient of generalized loops by homotopy rel boundary.
4. Because the quotient is a subsingleton, `[f] = [g]`.
5. `Quotient.exact` turns this equality into the setoid relation. By definition, that relation is `f.HomotopicRel g (Cube.boundary (Fin n))`.

## Why the hypothesis is needed
Nothing else in the assumptions controls the higher homotopy of `E`. Asphericity is assumed only for the ambient complex `C`, and an inclusion `E → C` need not be injective on `π_n`. For a general space with a subspace, the statement fails: a 2-sphere has nontrivial `π_2` and sits inside a contractible 3-ball. So the claim that cube maps into `E` with fixed boundary always deform into each other rel boundary is exactly what the Whitehead conjecture provides when the dimension is at most 2. Without it, no available argument rules out a 2-cube map into `E` that wraps an essential sphere.

```lean
open Topology Topology.RelCWComplex

/-- Any two `n`-cube maps (`n ≥ 2`) into a connected subcomplex of a connected aspherical
CW complex of dimension at most 2 that send the cube's boundary to the same point are
homotopic relative to the boundary. -/
def Result : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C],
    (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n)) →
    IsConnected C →
    IsAsphericalSpace C →
    ∀ E : Subcomplex C, IsConnected E.carrier →
    ∀ n : ℕ, 2 ≤ n → ∀ (e : E.carrier) (f g : C(Fin n → unitInterval, E.carrier)),
      (∀ y ∈ Cube.boundary (Fin n), f y = e) →
      (∀ y ∈ Cube.boundary (Fin n), g y = e) →
      f.HomotopicRel g (Cube.boundary (Fin n))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: Result just restates what the Hypothesis concludes. It is not a consequence of it.

- **Why MATCH is YES:** The English matches Result: same assumptions, and two cube maps with the same boundary point are homotopic rel boundary. The "in particular, deformable to the constant map" remark follows because the constant map is one of those maps. The English drops the ambient Hausdorff space X, but that is harmless.
- **Why FROM_WILD is NO:** In Mathlib, `HomotopyGroup (Fin n) E e` is by definition the quotient of loops (`GenLoop`) by homotopy rel boundary. So "π_n(E,e) is a subsingleton" and "any two such loops are homotopic rel boundary" say the same thing; `Quotient.exact` just moves between the two forms. Result is the Hypothesis's conclusion at one n and one basepoint, with the quotient unfolded. That is a special case or restatement, so the conjecture is used only as a pass-through. Result is no easier and no harder than the conjecture, and nothing new comes out of it. The "why the hypothesis is needed" section (the S²-in-a-ball example) only shows that the restatement isn't trivially true. It doesn't show that anything is derived.
- **Why NOVELTY is KNOWN:** This is Whitehead's asphericity conjecture itself. A connected 2-complex is aspherical iff π₂ = 0, so this is the standard form of the conjecture.
- **Status of the conjecture (context only):** One search turned up a claimed proof by Kawauchi via ribbon sphere-links ([arXiv:2303.04368](https://arxiv.org/abs/2303.04368v1)); I found no sign the community has accepted it. Other references: [MathWorld](https://mathworld.wolfram.com/WhiteheadAsphericityConjecture.html), [Cambridge paper](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/abs/on-2dimensional-aspherical-complexes-and-a-problem-of-j-h-c-whitehead/C0DCBDF7B3FCFDEE64FF59F981DB1B95), [OMU preprint](https://omu.ac.jp/orp/ocami/assets/22_21.pdf), [arXiv:2612.00596](https://arxiv.org/pdf/2612.00596). The search summary also said MathWorld cites a late-2026 preprint (arXiv:2612.22493) reporting a proof. I didn't verify that, and it doesn't affect this verdict.

Verdict: not worth keeping. It's a tautological repackaging of the hypothesis.
