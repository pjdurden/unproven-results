# Connected aspherical 2-complexes are closed under taking connected subcomplexes, at every depth

- Hypothesis: #44 Whitehead asphericity conjecture ([file](../../hypotheses/044-whitehead-asphericity-conjecture.md), [Lean](../../formal/H044.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [044-connected-aspherical-2-complexes-are-closed-under-taking-con-try1.lean](044-connected-aspherical-2-complexes-are-closed-under-taking-con-try1.lean)

## Result

Call a CW complex an *aspherical 2-complex* if it has no cells of dimension above 2, is connected, and is aspherical. Let `C` be an aspherical 2-complex and let `E` be a connected subcomplex of `C`, with the CW structure `E` inherits from `C`. Then:

1. `E` is itself an aspherical 2-complex.
2. Let `F` be any connected subcomplex of `E`, where "subcomplex" is taken with respect to `E`'s own inherited CW structure. Then `F` is also an aspherical 2-complex.

So the class of aspherical 2-complexes is closed under passing to connected subcomplexes. Because `E` belongs to the class again, the closure can be repeated, and nested subcomplexes stay aspherical at every stage.

## How it follows from the hypothesis

1. **`E` has dimension at most 2.** The cells of `E` in dimension `n` are a subset of the cells of `C` in dimension `n`. So if `C` has no `n`-cells for `n > 2`, neither does `E`. Each cell `e` of `E` maps to the cell `e.1` of `C`, and an empty cell type stays empty. This step does not use the hypothesis.
2. **`E` is aspherical.** This is the conjecture applied to `C` and `E`.
3. **`E` is an aspherical 2-complex.** It is connected by assumption, and steps 1 and 2 give the rest.
4. **`F` has dimension at most 2.** This is the argument of step 1 again, now applied to `F` inside `E`. It uses the dimension bound for `E` from step 1.
5. **`F` is aspherical.** This is the conjecture applied a second time, now with `E` as the ambient complex. The inputs it needs about `E` (dimension bound, connectedness, asphericity) are exactly what steps 1 to 3 established.

## Why the hypothesis is needed

The only content in the Result beyond cell bookkeeping is the asphericity of `E` and `F`. Nothing in Mathlib connects the higher homotopy groups of a subcomplex to those of the ambient complex. Deleting cells can in general change homotopy groups in either direction, so there is no general reason a subcomplex of an aspherical space should be aspherical. Asphericity of `E` and `F` is exactly the claim Whitehead's conjecture makes and which is still open.

Step 5 also needs more than one use of the conjecture. `F` is a subcomplex of `E`'s inherited structure, not of `C`. To apply the conjecture with `E` as the ambient complex, `E` must first be known to be a connected, aspherical complex of dimension at most 2, and that is the first application of the conjecture.

```lean
open Topology Topology.RelCWComplex

/-- A connected aspherical CW complex of dimension at most 2. -/
def IsAsph2Complex {X : Type} [TopologicalSpace X] (C : Set X) [CWComplex C] : Prop :=
  (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n)) ∧ IsConnected C ∧ IsAsphericalSpace C

/-- Connected aspherical 2-complexes are closed under passing to connected subcomplexes
(with their induced CW structure), and this closure can be iterated. -/
def Result : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C],
    IsAsph2Complex C →
    ∀ E : Subcomplex C, IsConnected (E : Set X) →
      IsAsph2Complex (E : Set X) ∧
      ∀ F : Subcomplex (E : Set X), IsConnected (F : Set X) → IsAsph2Complex (F : Set X)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches the Lean statement. `IsAsph2Complex` bundles three conditions: no cells above dimension 2, connected, and aspherical. The Result says that `E` satisfies all three, and so does every connected `F` that is a subcomplex of `E` in `E`'s inherited structure. The English says the same thing and claims nothing more. "At every depth" is only commentary on the two-level statement, so it does not overclaim.
- **From the wild part.** The only non-bookkeeping content is the asphericity of `E` and `F`, and both come from applying the Hypothesis directly: once with `C` as the ambient complex, then again with `E`. The dimension bound for a subcomplex is a trivial injection of cell types and does not use the Hypothesis. Connectedness is assumed. The Result is therefore the conjecture applied twice. That is an instantiation, not a consequence that rests on the conjecture in any interesting way. The "closure, iterated" framing adds nothing either. In the classical setting a subcomplex of a subcomplex is already a subcomplex of `C`, so a single application covers `F`. In Lean the second application is needed only because Mathlib treats an inherited structure as a separate instance, which is a formalisation artefact.
- **Novelty.** "Aspherical 2-complexes are closed under connected subcomplexes" is the standard phrasing of Whitehead's conjecture itself. Iterating it is immediate. Context from the search: Kawauchi has an arXiv preprint (2023, revised 2024) claiming a proof of the full conjecture, but I found no sign it has been accepted. Older literature treats the conjecture as open, with only special cases proved (for example, a subcomplex with one 2-cell, or a finite, abelian or free π₁).
- **Search:** "Whitehead asphericity conjecture subcomplex of aspherical 2-complex aspherical".
- **Verdict:** Not worth keeping. It restates the hypothesis.

Sources:
- [Kawauchi, Whitehead aspherical conjecture via ribbon sphere-link (arXiv 2303.04368)](https://arxiv.org/abs/2303.04368v1)
- [Cambridge: On 2-dimensional aspherical complexes and a problem of J.H.C. Whitehead](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/abs/on-2dimensional-aspherical-complexes-and-a-problem-of-j-h-c-whitehead/C0DCBDF7B3FCFDEE64FF59F981DB1B95)
- [OCAMI preprint 22-21](https://omu.ac.jp/orp/ocami/assets/22_21.pdf)
- [Wikipedia: Whitehead conjecture](https://en.wikipedia.org/wiki/Whitehead_conjecture)
