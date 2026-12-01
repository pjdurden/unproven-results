# Connected subcomplexes of connected subcomplexes of an aspherical 2-complex are aspherical

- Hypothesis: #44 Whitehead asphericity conjecture ([file](../../hypotheses/044-whitehead-asphericity-conjecture.md), [Lean](../../formal/H044.lean))
- Date: 2026-12-01
- Status: REJECTED
- Lean: [044-connected-subcomplexes-of-connected-subcomplexes-of-an-asphe-try1.lean](044-connected-subcomplexes-of-connected-subcomplexes-of-an-asphe-try1.lean)

## Result
Let C be a connected, aspherical CW complex with no cells above dimension 2, sitting in a Hausdorff space X. Let E be a connected subcomplex of C, and give E its own induced CW structure. Then every connected subcomplex F of E is aspherical. Here F is a subcomplex of E's CW structure, not assumed to be a subcomplex of C. So connected subcomplexes of C pass the Whitehead property down to their own connected subcomplexes, and this holds at every depth.

## How it follows from the hypothesis
1. Apply the hypothesis to C and the connected subcomplex E. This shows E is aspherical.
2. The cells of E in each dimension n are a subset of the cells of C in dimension n. C has no cells above dimension 2, so E has none either. E is therefore a CW complex of dimension at most 2.
3. E is connected by assumption, aspherical by step 1, and of dimension at most 2 by step 2. Apply the hypothesis a second time, now with E as the ambient complex and F as its connected subcomplex. This shows F is aspherical.

## Why the hypothesis is needed
The Result asks for π_n(F) to vanish for all n ≥ 2. The only assumptions are that F is a connected piece of a connected piece of an aspherical 2-complex. Step 1 is already an instance of the open conjecture: E is a connected subcomplex of an aspherical 2-complex, and nothing else forces it to be aspherical. Mathlib has no general mechanism that shows spherical classes cannot appear when cells are deleted. The second application of the hypothesis, to E's own cell structure, is what controls F.

```lean
open Topology Topology.RelCWComplex

/-- In a connected aspherical CW complex of dimension at most 2, every connected
subcomplex of a connected subcomplex (with its induced CW structure) is aspherical. -/
def Result : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C],
    (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n)) →
    IsConnected C →
    IsAsphericalSpace C →
    ∀ E : Subcomplex C, IsConnected E.carrier →
      ∀ F : Subcomplex (E : Set X), IsConnected F.carrier → IsAsphericalSpace F.carrier
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** Steps 1–3 of the English match the Lean `Result`: C connected, aspherical, no cells above dimension 2, Hausdorff ambient space; E a connected subcomplex; F a connected subcomplex of E's induced CW structure. But the English also says "this holds at every depth." `Result` only covers two levels, C ⊇ E ⊇ F. Iterating to any depth would need an induction that `Result` does not state. That is an overclaim, so the answer is NO.
- **From the wild part.** The hypothesis is used twice, in a purely mechanical way. Nothing here goes beyond what Hypothesis already gives:
  - A subcomplex F of a subcomplex E of C is, mathematically, a subcomplex of C. It is a union of cells of C, closed under taking closures. So `Result` is just the conjecture applied to C and F, a special case wearing different notation.
  - The only new ingredient is the formal fact that subcomplexes have at most 2-dimensional cells and are closed under nesting. That is routine.
  - The dependence on the conjecture is real only in the sense that `Result` restates it. Restatements and special cases count as NO. There is no new mathematical content.
- **Novelty.** This is immediate from the conjecture's statement. It is also implicit in the standard reductions: Gersten's equivalent form uses subcomplexes of contractible 2-complexes, and Kawauchi lifts a subcomplex to the universal cover. Side note: Kawauchi's arXiv preprint (2303.04368) claims to prove the full conjecture. Its acceptance is unclear, and other sources still describe the conjecture as open.
- **Searches:** "Whitehead asphericity conjecture subcomplex of a subcomplex aspherical 2-complex".
- **Sources:**
  - [Wikipedia, Whitehead conjecture](https://en.wikipedia.org/wiki/Whitehead_conjecture)
  - [Kawauchi, arXiv 2303.04368](https://arxiv.org/abs/2303.04368v1)
  - [Kawauchi, OCAMI preprint](https://omu.ac.jp/orp/ocami/assets/22_21.pdf)
  - [Cambridge, "On 2-dimensional aspherical complexes and a problem of J.H.C. Whitehead"](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/abs/on-2dimensional-aspherical-complexes-and-a-problem-of-j-h-c-whitehead/C0DCBDF7B3FCFDEE64FF59F981DB1B95)
  - [Glasgow Math. J., "An embedding for π2 of a subcomplex of a finite contractible two-complex"](https://www.cambridge.org/core/journals/glasgow-mathematical-journal/article/an-embedding-for-2-of-a-subcomplex-of-a-finite-contractible-twocomplex/10882E5C00C7FD1EBA33772C2C6637D3)
- **Verdict:** Not worth keeping. It is a nested restatement of the hypothesis.
