# Cube rigidity for connected subcomplexes of aspherical 2-complexes

- Hypothesis: #44 Whitehead asphericity conjecture ([file](../../hypotheses/044-whitehead-asphericity-conjecture.md), [Lean](../../formal/H044.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [044-cube-rigidity-for-connected-subcomplexes-of-aspherical-2-com-try1.lean](044-cube-rigidity-for-connected-subcomplexes-of-aspherical-2-com-try1.lean)

## Result
Take a Hausdorff space `X` and a CW complex `C ⊆ X` with no cells above dimension 2. Suppose `C` is connected and cube-rigid. Cube-rigid means: for every `n ≥ 2` and every basepoint `y`, any two maps `[0,1]^n → C` that send the boundary of the cube to `y` are homotopic relative to the boundary. Then every connected subcomplex `E` of `C` is also cube-rigid. In words: any two based `n`-cubes in `E` can be deformed into each other inside `E`, with the boundary held at the basepoint. Nothing in the statement refers to homotopy groups.

## How it follows from the hypothesis
1. Lemma `cubesRigid_iff`: for any space `Y`, cube rigidity is equivalent to asphericity (`π_n(Y, y)` is a subsingleton for all `n ≥ 2` and all `y`).
   - Cube rigidity implies asphericity: `π_n(Y, y)` is the quotient of based `n`-cubes by homotopy rel boundary. So, by quotient induction on two classes, any two classes are equal (`Quotient.sound`).
   - Asphericity implies cube rigidity: two cubes have equal classes in a subsingleton, so they are homotopic rel boundary (`Quotient.exact`).
2. Lemma, forward direction: the cube-rigid complex `C` is aspherical.
3. The Whitehead hypothesis then makes the connected subcomplex `E` aspherical.
4. Lemma, reverse direction: `E` is cube-rigid.
5. The converse also holds. If `C` is aspherical, it is cube-rigid, so `Result` gives cube rigidity of `E` and step 1 turns that back into asphericity. So `Result` is equivalent to `Hypothesis`.

## Why the hypothesis is needed
`Result` is logically equivalent to `Hypothesis` (theorem `reverse`). Proving it outright would therefore prove Whitehead's asphericity conjecture, which is open. Without the hypothesis, nothing stops a 2-sphere from appearing among the subcomplexes. The 2-sphere is not cube-rigid: a degree-one map of the 2-cube cannot be deformed to the constant map rel boundary.

```lean
open Topology Topology.RelCWComplex

/-- `Y` is cube-rigid: for `n ≥ 2`, any two maps of the `n`-cube into `Y` sending the boundary
to the basepoint `y` are homotopic relative to the boundary. -/
def CubesRigid (Y : Type*) [TopologicalSpace Y] : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ y : Y, ∀ p q : GenLoop (Fin n) Y y, GenLoop.Homotopic p q

def Result : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C],
    (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n)) →
    IsConnected C →
    CubesRigid C →
    ∀ E : Subcomplex C, IsConnected E.carrier → CubesRigid E.carrier
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English statement matches `Result`. It has the same hypotheses: `X` is Hausdorff, `C` is a CW complex with no cells above dimension 2, and `C` is connected. The conclusion is also the same: every connected subcomplex `E` is cube-rigid. "Cube-rigid" correctly unpacks `GenLoop.Homotopic`, meaning homotopy rel boundary of based n-cubes for n ≥ 2. The extra remarks (equivalence with `Hypothesis`, the 2-sphere example) are commentary, not additional claims, and they are accurate.
- **FROM_WILD:** This is a restatement, not a consequence. `CubesRigid Y` is the definition of `IsAsphericalSpace Y` with the quotient `HomotopyGroup = GenLoop/Homotopic` unfolded. `cubesRigid_iff` is just `Quotient.sound` / `Quotient.exact`. The submission itself proves `Result ↔ Hypothesis`. So the hypothesis is not used to derive anything new; `Result` is the Whitehead conjecture under a different definition name. That fails the "restatement or special case" test. Nothing here is worth keeping.
- **NOVELTY:** `Result` is Whitehead's 1941 asphericity conjecture, which is well known. Gersten (2014) and others record the standard reduction to subcomplexes of contractible 2-complexes. Known special cases include a subcomplex with a single 2-cell and a subcomplex with finite or abelian π₁. Status note: Kawauchi's arXiv preprint 2303.04368 (2023, v2 2024) claims a full proof. I found no peer-reviewed confirmation, so "open" is a fair label, but it's worth checking. Either way, this submission adds nothing.
- Search: "Whitehead asphericity conjecture subcomplex aspherical 2-complex".

Sources:
- [Wikipedia: Whitehead conjecture](https://en.wikipedia.org/wiki/Whitehead_conjecture)
- [Kawauchi, Whitehead aspherical conjecture via ribbon sphere-link (arXiv 2303.04368)](https://arxiv.org/abs/2303.04368v1)
- [Cambridge: On 2-dimensional aspherical complexes and a problem of J.H.C. Whitehead](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/abs/on-2dimensional-aspherical-complexes-and-a-problem-of-j-h-c-whitehead/C0DCBDF7B3FCFDEE64FF59F981DB1B95)
- [Large Random Simplicial Complexes II (arXiv 1509.04837), status remark](https://arxiv.org/pdf/1509.04837)
- [Asphericity for certain groups of cohomological dimension 2 (arXiv 1501.06875)](https://arxiv.org/pdf/1501.06875)
