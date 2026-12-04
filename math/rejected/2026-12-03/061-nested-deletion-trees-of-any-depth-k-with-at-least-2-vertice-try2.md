# Nested deletion trees of any depth k with at least 2 vertices left at the bottom determine a finite graph up to isomorphism

- Hypothesis: #61 Reconstruction conjecture ([file](../../hypotheses/061-reconstruction-conjecture.md), [Lean](../../formal/H061.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [061-nested-deletion-trees-of-any-depth-k-with-at-least-2-vertice-try2.lean](061-nested-deletion-trees-of-any-depth-k-with-at-least-2-vertice-try2.lean)

## Result

Fix k ≥ 0 and finite graphs G, H with |V(G)| ≥ k + 2. Say G and H are *k-fold hypomorphic* under the following recursive definition:
- 0-fold hypomorphic means isomorphic.
- (k+1)-fold hypomorphic means there is a bijection σ : V(G) → V(H) such that, for every vertex v, the cards G − v and H − σv are k-fold hypomorphic.

The claim: k-fold hypomorphic graphs are isomorphic.

At each level a new bijection may be chosen separately for every card. The cards are never required to be isomorphic to each other. Only the leaves of the tree are compared. In the extreme case k = n − 2 the leaves are 2-vertex graphs, so the only thing compared at a leaf is whether the last two surviving vertices are adjacent. The claim says this loosely organised data, a tree of deletion orders with "edge or non-edge" at the leaves, still determines G up to isomorphism.

## How it follows from the hypothesis

1. Induct on k, generalising over the vertex types, the Fintype instances and both graphs. For k = 0 the data is an isomorphism, so there is nothing to prove.
2. Step k → k+1. Take the top-level bijection σ. For each v the card G − v has |V| − 1 vertices. Since |V| ≥ k + 3, the card has at least k + 2 vertices.
3. The cards G − v and H − σv are k-fold hypomorphic, so by the induction hypothesis they are isomorphic for every v.
4. So σ is a hypomorphism from G to H in the sense of `Hypomorphic`. Since |V| ≥ k + 3 ≥ 3, the Hypothesis gives G ≅ H.

The Hypothesis is used once at every level of the tree, on graphs with n, n − 1, …, n − k + 1 vertices. The bound k + 2 ≤ n is exactly what keeps every one of these graphs at 3 or more vertices.

## Why the hypothesis is needed

The case k = 1 of Result is the full reconstruction conjecture: 1-fold hypomorphic is the same as `Hypomorphic`, and the bound becomes 3 ≤ n. The `reverse` theorem below proves Result → Hypothesis, so Result is equivalent to the open conjecture and cannot be proved without it.

Result also says more than the conjecture. For k ≥ 2 its hypothesis is strictly weaker than having the same deck, because the cards never need to match. The conclusion follows only by applying the conjecture again at every depth, inside the induction.

```lean
/-- `NestedHyp k V W G H`: `G` and `H` are `k`-fold hypomorphic.
Level 0 means isomorphic. Level `k+1` means some bijection `σ` makes every card `G - v`
`k`-fold hypomorphic to the card `H - σ v`. -/
def NestedHyp : (k : ℕ) → (V W : Type) → SimpleGraph V → SimpleGraph W → Prop
  | 0, _, _, G, H => Nonempty (G ≃g H)
  | k + 1, V, W, G, H => ∃ σ : V ≃ W, ∀ v : V,
      NestedHyp k ↥({v}ᶜ : Set V) ↥({σ v}ᶜ : Set W)
        (G.induce ({v}ᶜ : Set V)) (H.induce ({σ v}ᶜ : Set W))

/-- A finite graph with at least `k + 2` vertices is determined up to isomorphism by any
`k`-level nested deletion tree. -/
def Result : Prop :=
  ∀ (k : ℕ) (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    k + 2 ≤ Fintype.card V → NestedHyp k V W G H → Nonempty (G ≃g H)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **Match.** The English matches the Lean. NestedHyp 0 means isomorphic. NestedHyp (k+1) means there is a bijection σ such that each card G − v and its matching card H − σv are k‑fold hypomorphic. The condition k + 2 ≤ |V| is the same as "at least 2 vertices left at the bottom". Nothing in the English goes beyond the Lean statement.
  - The size of W is never bounded directly, but that does no harm: when k ≥ 1, σ forces |W| = |V|, and when k = 0 the data is already an isomorphism.
- **From the wild part.** No. The submission itself shows that Result is equivalent to the Hypothesis: k = 1 is exactly the conjecture, and its reverse theorem proves Result → Hypothesis. The forward direction is just induction. At each level the Hypothesis turns "the matched cards are isomorphic" into "the two graphs are isomorphic", and the induction stacks these steps.
  - The case k = 0 is trivial, k = 1 restates the conjecture, and k ≥ 2 is the conjecture applied repeatedly by routine induction. The only extra work is counting vertices so the "≥ 3" condition holds at every level.
  - The point that the cards need not match each other at depth ≥ 2 sounds stronger than it is. Applying the conjecture once more at each level removes that difference immediately. Nothing new about reconstruction is learned. This counts as an equivalent restatement or iterated corollary, not a consequence that depends on the wild part in an interesting way.
- **Novelty.** One search found the k‑deck literature (Alon's "Combinatorial reconstruction problems") and hypomorphy variants. It also found a 2026 machine-learning preprint that defines iterated vertex deletion in connection with Kelly–Ulam. None of these states this exact nested-hypomorphism equivalence, so the result is not found as a published theorem. It is still the kind of folklore iteration an expert would write down at once.
- **Verdict.** Not worth keeping.

Sources:
- https://en.wikipedia.org/wiki/Reconstruction_conjecture
- https://www.tau.ac.il/~nogaa/PDFS/Publications2/Combinatorial reconstruction problems.pdf
- https://arxiv.org/html/2602.21557v3
- https://arxiv.org/abs/math/0601118
