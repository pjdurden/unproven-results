# Whitehead's conjecture implies that the union of two overlapping connected subcomplexes is aspherical

- Hypothesis: #44 Whitehead asphericity conjecture ([file](../../hypotheses/044-whitehead-asphericity-conjecture.md), [Lean](../../formal/H044.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [044-whitehead-s-conjecture-implies-that-the-union-of-two-overlap-try1.lean](044-whitehead-s-conjecture-implies-that-the-union-of-two-overlap-try1.lean)

## Result
Let C be a connected, aspherical CW complex of dimension at most 2. Let E and F be connected subcomplexes of C that share at least one point. Then the union E ∪ F is aspherical: π_n(E ∪ F, y) is trivial for every n ≥ 2 and every basepoint y.

There is no requirement that E ∩ F be connected, or that E and F be aspherical to begin with. Gluing results of van Kampen or Whitehead type need connected or aspherical pieces, so they do not cover this. If E ∩ F is disconnected, the union can pick up new 2-dimensional homotopy even when E and F are both aspherical.

## How it follows from the hypothesis
1. **Union subcomplex (`unionSub`).** Two subcomplexes E and F of C have a union subcomplex. Its carrier is E ∪ F and its cells are those of E together with those of F. The carrier is closed because it is a union of two closed sets. The defining identity (the carrier equals the union of its open cells) comes from the identities for E and F by regrouping unions.
2. **Its carrier (`unionSub_carrier`).** The carrier of this subcomplex is exactly `E.carrier ∪ F.carrier`.
3. **Connectedness.** E and F are connected and share a point x. So E ∪ F is connected (`IsConnected.union`).
4. **Applying the hypothesis.** C is a connected aspherical complex of dimension at most 2, and the union subcomplex is connected. Whitehead's conjecture therefore makes it aspherical. Rewriting with step 2 gives asphericity of `E.carrier ∪ F.carrier`.
5. **Converse (`reverse`).** Take F = E. Then E ∩ E = E is nonempty because E is connected, and E ∪ E = E. So Result gives back the Hypothesis exactly.

## Why the hypothesis is needed
Result with F = E is the Whitehead asphericity conjecture word for word, as `reverse` shows. So an unconditional proof of Result would settle a problem that has been open since 1941. The content comes entirely from the conjecture: removing cells from an aspherical 2-complex cannot create spherical classes. Here the removed cells are all cells outside E ∪ F.

```lean
open Topology Topology.RelCWComplex

/-- In a connected aspherical CW complex of dimension at most 2, the union of any two
connected subcomplexes that meet is aspherical. -/
def Result : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C],
    (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n)) →
    IsConnected C →
    IsAsphericalSpace C →
    ∀ E F : Subcomplex C, IsConnected E.carrier → IsConnected F.carrier →
      (E.carrier ∩ F.carrier).Nonempty →
      IsAsphericalSpace (E.carrier ∪ F.carrier : Set X)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The core English statement fits the Lean Result: C is a connected aspherical CW complex with no cells above dimension 2, E and F are connected subcomplexes that share a point, and E ∪ F is aspherical. The commentary oversells it in two places:
  - It says "Gluing results … do not cover this." That makes it sound like the gluing gives new content, but none comes from gluing.
  - It says the union "can pick up new 2-dimensional homotopy" when E ∩ F is disconnected. That holds for general spaces, but under the hypothesis it can't happen inside C, so it's beside the point. Neither remark changes what is formally claimed, so the answer stays YES.
- **From the wild part: no.** Result is the hypothesis restated.
  - The union of two subcomplexes is a subcomplex, and the union of two connected sets that share a point is connected. Both are basic facts.
  - So Result is just the Whitehead conjecture applied to the single subcomplex E ∪ F.
  - The submission's own `reverse` step (set F = E) gets the Hypothesis back from Result, so the two are logically equivalent.
  - Everything that matters lives in the conjecture. The new part (closure under union) is routine CW-complex bookkeeping. This is a restatement or special case of the conjecture, not a consequence of its wild content in any meaningful sense, so the answer is NO.
- **Novelty: known.** This is the conjecture itself in different words: "every connected subcomplex," and a union of subcomplexes is one. Reductions that write the complex as a union of subcomplexes are standard in the literature (Cockcroft-type results; see the Cambridge paper below). No new mathematical content.
- **Side note on status.** Kawauchi's 2023 arXiv preprint claims a proof of the full conjecture, but I found nothing showing it has been accepted. Either way, the Result's status is exactly the same as the conjecture's.
- **Verdict:** discard.

Searches run: "Whitehead asphericity conjecture union of subcomplexes aspherical equivalent formulation"

Sources:
- [Whitehead conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Whitehead_conjecture)
- [On 2-dimensional aspherical complexes and a problem of J.H.C. Whitehead (Cambridge)](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/abs/on-2dimensional-aspherical-complexes-and-a-problem-of-j-h-c-whitehead/C0DCBDF7B3FCFDEE64FF59F981DB1B95)
- [Kawauchi, arXiv 2303.04368](https://arxiv.org/abs/2303.04368v1)
- [A new approach to Whitehead's asphericity question (arXiv 1203.5348)](https://arxiv.org/pdf/1203.5348)
- [Large Random Simplicial Complexes II (arXiv 1509.04837)](https://arxiv.org/pdf/1509.04837)
