# Every ordinal-indexed sequence of graphs has an earlier member embedding into a later one

- Hypothesis: #73 Vopenka's principle ([file](../../hypotheses/073-vopenka-s-principle.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [073-every-ordinal-indexed-sequence-of-graphs-has-an-earlier-memb-try1.lean](073-every-ordinal-indexed-sequence-of-graphs-has-an-earlier-memb-try1.lean)

## Result
Take any family of simple graphs `G α`, one for each ordinal `α` in `Ordinal.{0}`, each on its own vertex type in `Type`. Then there are ordinals `α < β` such that `G α` embeds into `G β` as an induced subgraph. The map is injective, and two vertices are adjacent exactly when their images are adjacent. The direction matters: the graph with the smaller index goes into the graph with the larger index.

## How it follows from the hypothesis
1. **Encoding.** For each `α`, build one binary structure on `α.ToType ⊕ V α`. On the left part the relation is `≤` of the well-order `α.ToType`. On the right part it is the adjacency of `G α`. No pair with one point in each part is related. Call this structure `codeB V G α`.
2. **What an elementary embedding keeps.** An elementary embedding is injective, and it preserves the binary relation in both directions (`R2_map`, `elem_good`).
3. **The parts stay separate (`key`).** Every left point is related to itself, because `≤` is reflexive. No right point is related to itself, because simple graphs have no loops. The relation is preserved both ways, so left points go to left points and right points go to right points.
4. **Reading off the two pieces.** On the left part the map gives an order embedding `α.ToType ↪o β.ToType`, so `α ≤ β` by `Ordinal.type_le_iff'`. On the right part it gives an injective map that preserves adjacency in both directions. That is an embedding `G α ↪g G β`.
5. **The coding is injective.** If `codeB α = codeB β`, the identity map satisfies the conditions of step 4 in both directions. So `α ≤ β` and `β ≤ α`, which gives `α = β`.
6. **The class is not set-sized.** By step 5, the range of the coding contains a copy of `Ordinal.{0}`. That type is not `Small.{0}` (`not_small_ordinal`), so the range is not small either.
7. **Applying the hypothesis.** Vopenka's principle gives two distinct members `codeB α` and `codeB β` and an elementary embedding of the first into the second. Since the members are distinct, `α ≠ β`. Step 4 gives `α ≤ β`, so `α < β`, and it also gives the graph embedding.

## Why the hypothesis is needed
The Result assumes nothing about the graphs. The family can be any class-length sequence of graphs, chosen using full choice. In ZFC one can build set-length sequences of pairwise rigid graphs of any length. What cannot be done, once a principle of Vopenka strength holds, is to carry such a construction through all the ordinals. Lean's type theory has about the strength of ZFC plus a supply of inaccessible cardinals, which is much weaker than Vopenka's principle. The direction `α < β` comes from the order part of the encoding in step 4. Counting isomorphism types alone does not give it.

```lean
/-- Every ordinal-indexed family of simple graphs (one graph per ordinal, each on a
set-sized vertex type) contains an earlier graph that embeds, as an induced subgraph,
into a later one. -/
def Result : Prop :=
  ∀ (V : Ordinal.{0} → Type) (G : ∀ α, SimpleGraph (V α)),
    ∃ α β : Ordinal.{0}, α < β ∧ Nonempty (SimpleGraph.Embedding (G α) (G β))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim matches the Lean `Result`. The graphs are simple graphs indexed by `Ordinal.{0}`, each on a vertex type in `Type`. "Embedding" means an induced embedding: injective, with adjacency preserved both ways. The direction `α < β` from the smaller index to the larger is stated correctly. The one-line summary leaves out "induced" and "simple", but the detailed English includes both.
- **FROM_WILD: the hypothesis is genuinely needed.** Lean alone cannot prove `Result`. Take a model where `Type 0` is V_κ with κ the least inaccessible. That κ is not a Vopěnka cardinal, so ZFC's construction of a proper class of rigid graphs with no maps between them gives an ordinal-indexed family of length κ with no forward embeddings. So `Result` really depends on a principle of Vopěnka strength.
- **FROM_WILD: but it is a special case, so the answer is NO.** `Result` is a weakened form of a known equivalent of Vopěnka's principle: for every Ord-indexed sequence of structures there are α<β and an elementary embedding M_α → M_β. Kanamori, *The Higher Infinite*, §24, and the "natural sequences" restatement cited in arXiv 2109.06079 both give this form. `Result` narrows it to graphs and to induced embeddings. The proof's tricks are standard: tag each graph with a copy of α ordered by ≤ to get the direction, and use reflexive vs. irreflexive points to keep the two parts apart. Under the rule that restatements and special cases count as NO, this is a textbook corollary, not new content.
- **NOVELTY.** The graph-sequence forms are well studied. Weak Vopěnka's Principle, about Ord-indexed graph sequences with homomorphisms in one direction only, is treated in arXiv 1907.00284 and 1909.09333. Adámek–Rosický prove that VP is equivalent to "Ord does not fully embed into Gra". The `If true` line of the hypothesis already lists that conditional result as known. I did not find this exact induced-embedding wording in print, but it is a routine consequence.
- **Search:** "Vopenka's principle equivalent ordinal sequence of structures α<β elementary embedding graphs".

Sources:
- [Vopěnka's principle – Wikipedia](https://en.wikipedia.org/wiki/Vop%C4%9Bnka%27s_principle)
- [The Virtual Large Cardinal Hierarchy (arXiv 2109.06079)](https://arxiv.org/pdf/2109.06079)
- [The large cardinal strength of Weak Vopěnka's Principle (arXiv 1907.00284)](https://arxiv.org/pdf/1907.00284)
- [arXiv 1909.09333](https://arxiv.org/pdf/1909.09333.pdf)
- [Cantor's Attic – Vopěnka](https://neugierde.github.io/cantors-attic/Vopenka)
