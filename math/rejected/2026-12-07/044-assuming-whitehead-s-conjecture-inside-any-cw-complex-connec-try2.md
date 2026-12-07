# Assuming Whitehead's conjecture: inside any CW complex, connected subcomplexes of a connected aspherical subcomplex of dimension at most 2 are aspherical

- Hypothesis: #44 Whitehead asphericity conjecture ([file](../../hypotheses/044-whitehead-asphericity-conjecture.md), [Lean](../../formal/H044.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [044-assuming-whitehead-s-conjecture-inside-any-cw-complex-connec-try2.lean](044-assuming-whitehead-s-conjecture-inside-any-cw-complex-connec-try2.lean)

## Result
Let C be any CW complex in a Hausdorff space. There is no bound on its dimension, and it need not be connected or aspherical. Let F be a subcomplex of C with no cells above dimension 2, and assume F is connected and aspherical. Then every connected subcomplex E of C whose underlying set lies inside F is aspherical.

This differs from the hypothesis in two ways. The aspherical 2-complex F only has to sit somewhere inside a larger complex. And E is only assumed to lie inside F as a set. E is a subcomplex of C, not of F, so it is not known in advance that E's cells are cells of F.

## How it follows from the hypothesis
1. **Cells follow the sets (lemma `mem_I_of_subset`).** Suppose E ⊆ F as sets and j is a cell of E. Its open cell contains the point `map n j 0`, so it is nonempty and lies in E, hence in F. F is the union of its own open cells, so that point lies in some open cell k of F. Open cells of C are pairwise disjoint, so (n, j) = (m, k), and therefore j is a cell of F.
2. **F is a CW complex in its own right.** Mathlib's `CWComplex.Subcomplex.instCWComplex` gives this, and the cells of F in dimension n are the set `F.I n`. Since `F.I n = ∅` for n > 2, F has no cells of dimension above 2.
3. **E becomes a subcomplex E' of F.** E' has the same underlying set as E, and its index set in dimension n is the cells of F that belong to E. Step 1 shows that the open cells of E' are exactly the open cells of E, so their union is E's underlying set. E is closed, so E' is closed.
4. **Apply the hypothesis.** Use F as the ambient complex: it is Hausdorff, has dimension at most 2, and is connected and aspherical. Its connected subcomplex E' is then aspherical. E' has the same underlying set as E, so E is aspherical.

## Why the hypothesis is needed
Take F to be the whole complex C. The Result then says exactly that every connected subcomplex of a connected aspherical 2-complex is aspherical. That is Whitehead's 1941 question, which is still open. So the Result cannot be proved without settling the conjecture, and the hypothesis is the only input that gives asphericity of E. Everything else in the proof only moves the cell structure from C to F.

```lean
open Topology Topology.RelCWComplex

/-- Inside an arbitrary CW complex `C`, if a connected subcomplex `F` of dimension at most 2
is aspherical, then every connected subcomplex `E` of `C` whose underlying set lies in `F`
is aspherical. -/
def Result : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C]
    (F E : Subcomplex C),
    (∀ n : ℕ, 2 < n → F.I n = ∅) →
    E.carrier ⊆ F.carrier →
    IsConnected F.carrier → IsAsphericalSpace F.carrier →
    IsConnected E.carrier → IsAsphericalSpace E.carrier
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English matches the Lean Result. C is an arbitrary CW complex in a Hausdorff space. F is a subcomplex of C that is connected, aspherical and has no cells above dimension 2. E is a connected subcomplex of C whose carrier lies inside F. The conclusion is that E is aspherical. The English does not claim more than that.
- **FROM_WILD:** The Result is just the hypothesis restated. Setting F = C gives back the Hypothesis exactly, so the two statements are equivalent. The writeup admits this under "Why the hypothesis is needed". The only extra content is bookkeeping: if E sits inside F as a set, then E is a subcomplex of F, and a subcomplex is itself a CW complex. That is routine CW-complex housekeeping with no topology in it. The Result depends on the conjecture only because it *is* the conjecture. It is not a new consequence. Under the rules, a restatement or special case gets NO.
- **NOVELTY:** Saying "a subcomplex of a subcomplex is a subcomplex, so the ambient complex can be any CW complex" is standard and is used implicitly throughout the literature. Gersten and Kawauchi give known equivalent forms that are far stronger than this one: reductions to subcomplexes of contractible 2-complexes, to finite subcomplexes, and to locally finite complexes. Side note: Kawauchi posted a 2023 arXiv preprint (2303.04368) claiming a full proof. I found no evidence that it has been accepted, and Wikipedia still lists the conjecture as open.
- **Verdict:** Not worth keeping. It is a relabelled version of the hypothesis and adds no mathematical content.

Sources:
- [Kawauchi, Whitehead aspherical conjecture via ribbon sphere-link (arXiv 2303.04368)](https://arxiv.org/abs/2303.04368v1)
- [Kawauchi OCAMI notes](https://www.omu.ac.jp/orp/ocami/assets/24-5.pdf)
- [OCAMI 22_21](https://omu.ac.jp/orp/ocami/assets/22_21.pdf)
- [On 2-dimensional aspherical complexes and a problem of J.H.C. Whitehead (Cambridge)](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/abs/on-2dimensional-aspherical-complexes-and-a-problem-of-j-h-c-whitehead/C0DCBDF7B3FCFDEE64FF59F981DB1B95)
- [Asphericity for certain groups of cohomological dimension 2](https://arxiv.org/pdf/1501.06875)
- [Wikipedia: Whitehead conjecture](https://en.wikipedia.org/wiki/Whitehead_conjecture)
