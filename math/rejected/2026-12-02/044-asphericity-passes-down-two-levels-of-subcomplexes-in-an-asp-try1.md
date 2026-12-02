# Asphericity passes down two levels of subcomplexes in an aspherical 2-complex

- Hypothesis: #44 Whitehead asphericity conjecture ([file](../../hypotheses/044-whitehead-asphericity-conjecture.md), [Lean](../../formal/H044.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [044-asphericity-passes-down-two-levels-of-subcomplexes-in-an-asp-try1.lean](044-asphericity-passes-down-two-levels-of-subcomplexes-in-an-asp-try1.lean)

## Result
Let C be a connected, aspherical CW complex of dimension at most 2 inside a Hausdorff space X. Let E be a connected subcomplex of C, and give E its own CW structure. Then every connected subcomplex F of E is aspherical: π_n(F, y) is trivial for all n ≥ 2 and every basepoint y.

The statement only mentions subcomplexes of E, and it never says that F is a subcomplex of C. The proof does not use that fact either. Instead it applies the conjecture twice: once to C, and once more to E as a complex in its own right.

## How it follows from the hypothesis
1. Apply the hypothesis to C and its connected subcomplex E. This shows E is aspherical.
2. E carries the CW structure induced from C. Its cells in degree n are a subset `E.I n` of the cells of C in degree n. For n > 2, C has no cells in degree n, so E has none either. So E has dimension at most 2.
3. E is connected by assumption, and aspherical by step 1. So E satisfies every condition of the hypothesis.
4. Apply the hypothesis again, now to E and its connected subcomplex F. This shows F is aspherical.

## Why the hypothesis is needed
In general, a connected subcomplex of an aspherical 2-complex is not known to be aspherical. That question is exactly Whitehead's open conjecture. The Result specialises to the case where E = C and F is any connected subcomplex. In that case it recovers the conjecture itself, so it cannot be proved without the conjecture. Asphericity of E is the essential input for the second application, and only the hypothesis supplies it.

A caveat: the Result is close to an instance of the hypothesis, because it is an iterated version of the conjecture. It is not a new structural consequence. I did not run the Lean below through a compiler, so it is unverified. It depends on two assumptions about Mathlib: that the subcomplex CW instance uses `E.I n` as its cells, and that `(E : Set X)` unfolds by definition to `E.carrier`.

```lean
open Topology Topology.RelCWComplex

/-- Iterated hereditary asphericity: inside a connected aspherical CW complex of
dimension at most 2, every connected subcomplex of a connected subcomplex
(with its induced CW structure) is aspherical. -/
def Result : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C],
    (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n)) →
    IsConnected C →
    IsAsphericalSpace C →
    ∀ E : Subcomplex C, IsConnected E.carrier →
    ∀ F : Subcomplex (E : Set X), IsConnected F.carrier →
      IsAsphericalSpace F.carrier
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches the Lean Result. It covers a Hausdorff ambient space X, a CW complex C of dimension at most 2 that is connected and aspherical, a connected subcomplex E with its induced CW structure, and any connected subcomplex F of E. The conclusion is that F is aspherical at every basepoint for every n ≥ 2. The English claims nothing more than this.
- **Does it rest on the conjecture?** No. The Result is the conjecture applied twice, which the write-up itself admits. A connected subcomplex of a connected subcomplex is just a connected subcomplex, so this is the "hereditarily aspherical" property that the conjecture already states. Taking E = C turns the Result back into the Hypothesis, so the two are logically equivalent. The only extra step is that E has no cells above dimension 2, which follows because E's cells are a subset of C's. That is routine bookkeeping. The conjecture is plugged in directly and nothing new is derived from it. This is a restatement.
- **Novelty.** The iterated form is the standard reading of the Whitehead conjecture: an aspherical 2-complex whose connected subcomplexes are all aspherical is called "hereditarily aspherical." The conjecture is still listed as open. Kawauchi posted a claimed proof on arXiv (2303.04368); I found no sign that experts have accepted it.
- **Verdict:** Not worth keeping. It is a trivial self-composition of the hypothesis and adds no new content.
- Search I ran: "Whitehead asphericity conjecture subcomplex of subcomplex aspherical 2-complex hereditary".

Sources:
- https://arxiv.org/abs/2303.04368v1
- https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/abs/on-2dimensional-aspherical-complexes-and-a-problem-of-j-h-c-whitehead/C0DCBDF7B3FCFDEE64FF59F981DB1B95
- https://omu.ac.jp/orp/ocami/assets/22_21.pdf
- https://arxiv.org/pdf/1304.7651
- https://en.wikipedia.org/wiki/Whitehead_conjecture
