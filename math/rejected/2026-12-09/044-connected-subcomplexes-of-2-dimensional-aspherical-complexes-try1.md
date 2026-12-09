# Connected subcomplexes of 2-dimensional aspherical complexes are hereditarily aspherical

- Hypothesis: #44 Whitehead asphericity conjecture ([file](../../hypotheses/044-whitehead-asphericity-conjecture.md), [Lean](../../formal/H044.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [044-connected-subcomplexes-of-2-dimensional-aspherical-complexes-try1.lean](044-connected-subcomplexes-of-2-dimensional-aspherical-complexes-try1.lean)

## Result
Take a connected CW complex C of dimension at most 2 that is aspherical, and a connected subcomplex E of C. Then:

1. E is again a CW complex of dimension at most 2.
2. E is aspherical.
3. Every connected subcomplex F of E is aspherical, where F is a subcomplex of the CW structure E inherits from C.

So asphericity passes to sub-subcomplexes at every level, not just one step down. It holds along any chain of nested connected subcomplexes.

## How it follows from the hypothesis
1. Apply the hypothesis to C and E. This shows that E (as a subspace) is aspherical.
2. Mathlib gives E its own CW structure (`CWComplex.Subcomplex.instCWComplex`). In that structure, the n-cells of E are the n-cells of C that lie in E, so each one comes with an underlying n-cell of C. C has no cells above dimension 2, so E has none either. E is therefore a CW complex of dimension at most 2.
3. E is connected by assumption and aspherical by step 1. Together with step 2, this means E meets every condition of the hypothesis in its own right.
4. Apply the hypothesis a second time, now with E as the ambient complex. This shows that every connected subcomplex F of E is aspherical.

## Why the hypothesis is needed
The second conjunct is exactly the Whitehead asphericity conjecture. The third conjunct includes the case F = E (the full subcomplex of E), so it still claims the conjecture.

Without the hypothesis, there is no known way to rule out a connected subcomplex that has a nonzero π₂, and the problem has been open since 1941. Only the dimension bound (step 2) holds unconditionally. The asphericity of E is what lets us apply the hypothesis a second time, and that asphericity comes from the hypothesis itself.

```lean
open Topology Topology.RelCWComplex

/-- Hereditary asphericity of connected subcomplexes of a 2-dimensional aspherical
CW complex: every connected subcomplex `E` is again a CW complex of dimension at
most 2, it is aspherical, and every connected subcomplex of `E` (for its induced
CW structure) is aspherical as well. -/
def Result : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C],
    (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n)) →
    IsConnected C →
    IsAsphericalSpace C →
    ∀ E : Subcomplex C, IsConnected E.carrier →
      (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell (E : Set X) n)) ∧
      IsAsphericalSpace E.carrier ∧
      ∀ F : Subcomplex (E : Set X), IsConnected F.carrier → IsAsphericalSpace F.carrier
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH (NO):** Conjuncts 1–3 of the English match the Lean Result: the dimension bound on E's induced CW structure, E aspherical, and every connected subcomplex F of E (for the induced structure) aspherical. But the English also says asphericity "holds along any chain of nested connected subcomplexes." Result only goes two levels down (C ⊇ E ⊇ F). An arbitrary-depth chain would need an induction that Result doesn't state. That is a small overclaim, and the rule says to answer NO when unsure.
- **FROM_WILD (NO):** The second conjunct is word for word the Hypothesis's conclusion, so Result restates the hypothesis. The third conjunct is the same hypothesis applied again to E. The extra work is only bookkeeping: subcomplexes inherit the dimension bound (via Mathlib's `Subcomplex.instCWComplex`), and E's connectedness and asphericity are passed back in. Also, a subcomplex of a subcomplex of C is already a subcomplex of C, so "hereditary" adds nothing a topologist would accept as new. No new idea is used.
- **NOVELTY (KNOWN):** This is the Whitehead asphericity conjecture itself (Whitehead, 1941), and the hereditary form follows from it immediately. Status: it is still listed as open. Kawauchi has an arXiv preprint (2303.04368, v1 March 2023, v2 April 2024) that claims a proof via ribbon sphere-links. I found no journal publication or independent confirmation, so treat it as a claim only. Special cases already proved: a subcomplex with only one 2-cell, and π₁ finite, abelian or free. Search run: "Whitehead asphericity conjecture subcomplex of aspherical 2-complex".
- **Verdict:** Not worth keeping. It is the conjecture applied to itself.

Sources:
- [Wikipedia: Whitehead conjecture](https://en.wikipedia.org/wiki/Whitehead_conjecture)
- [Kawauchi, Whitehead aspherical conjecture via ribbon sphere-link (arXiv 2303.04368)](https://arxiv.org/abs/2303.04368)
- [Cambridge PCPS: On 2-dimensional aspherical complexes and a problem of J.H.C. Whitehead](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/abs/on-2dimensional-aspherical-complexes-and-a-problem-of-j-h-c-whitehead/C0DCBDF7B3FCFDEE64FF59F981DB1B95)
- [Asphericity for certain groups of cohomological dimension 2 (arXiv 1501.06875)](https://arxiv.org/pdf/1501.06875)
