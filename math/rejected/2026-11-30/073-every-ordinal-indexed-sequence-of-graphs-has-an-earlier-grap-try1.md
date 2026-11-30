# Every ordinal-indexed sequence of graphs has an earlier graph that is an induced subgraph of a later one

- Hypothesis: #73 Vopenka's principle ([file](../../hypotheses/073-vopenka-s-principle.md), [Lean](../../formal/H073.lean))
- Date: 2026-11-30
- Status: REJECTED
- Lean: [073-every-ordinal-indexed-sequence-of-graphs-has-an-earlier-grap-try1.lean](073-every-ordinal-indexed-sequence-of-graphs-has-an-earlier-grap-try1.lean)

## Result
Take any family of simple graphs indexed by the ordinals, with one graph `G α` on a vertex type `V α` for each ordinal `α`. Then there are ordinals `α < β` and an induced embedding `G α ↪g G β`. An induced embedding is an injective map on vertices that keeps both adjacency and non-adjacency.

The direction is part of the result. The hypothesis gives an embedding between two distinct members of a class, but it does not say which way it goes. The result says the embedding always goes from an earlier index to a later one.

## How it follows from the hypothesis
1. **Gadget.** Fix a graph `G` on `V` and an ordinal `o`. Define a binary structure on `V ⊕ o.ToType` as follows:
   - On `V`, the relation is adjacency in `G`. Since `G` has no loops, no vertex is related to itself.
   - On the well-order `o.ToType`, the relation is `≤`, so every point is related to itself.
   - No pair that crosses between the two parts is related.

   Call this structure `gadget G o`.
2. **Splitting an embedding (`gadget_rel`, `inr_of_loop`, `inl_of_noloop`).** An embedding of structures keeps the relation in both directions. So it keeps self-loops, and it also keeps the absence of self-loops. As a result, graph vertices go to graph vertices and well-order points go to well-order points.
3. **What the two pieces give (`gadget_key`).** On the graph part, the embedding is an induced graph embedding `G ↪g H`. On the well-order part, it is an order embedding `α.ToType ↪o β.ToType`. Comparing order types then gives `α ≤ β`.
4. **The family is injective.** Set `F α = gadget (G α) α`. If `F α = F β`, the identity map is an embedding in both directions (`emb_of_eq`). Step 3 then gives `α ≤ β` and `β ≤ α`, so `α = β`.
5. **The family is not set-sized.** `F` is injective, so if its range were small then `Ordinal.{0}` would be small too. That is false: a small set of ordinals has an upper bound, but the set of all ordinals has none (`ord_not_small`).
6. **Using the hypothesis.** Apply Vopenka's principle to `range F`. It gives `F α ≠ F β` and an elementary embedding `F α → F β`. Every elementary embedding is an embedding, so step 3 gives `α ≤ β` and `G α ↪g G β`. Since `F α ≠ F β`, we also have `α ≠ β`, so `α < β`.

## Why the hypothesis is needed
Read in Lean's universe semantics, the result says the cardinal of `Type` behaves like a Vopenka cardinal: no sequence of graphs of that length avoids every forward induced embedding. Without a large-cardinal assumption of this kind, there can be a sequence of graphs indexed by the ordinals with no induced embedding between any two distinct members. For example, interpret `Type` by `V_κ`, where κ is the least inaccessible cardinal. In that model the result fails, so ZFC with universes cannot prove it. The proof uses the hypothesis twice. First, it supplies the embedding. Second, its requirement that the two structures be different is what makes the inequality `α < β` strict.

```lean
def Result : Prop :=
  ∀ (V : Ordinal.{0} → Type) (G : ∀ o, SimpleGraph (V o)),
    ∃ α β : Ordinal.{0}, α < β ∧ Nonempty (G α ↪g G β)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** In Mathlib, `G α ↪g G β` is a relation embedding of adjacency. It keeps both adjacency and non-adjacency, so it is an induced embedding, as the English says. "An earlier graph is an induced subgraph of a later one" is a fair reading of this, up to isomorphism. The vertex types live in `Type`, and `Ordinal.{0}` indexes the family. The English adds nothing that the Lean statement lacks.
- **Why FROM_WILD is NO.** The result does need large-cardinal strength, and the "least inaccessible" countermodel argument is right. But it is a standard equivalent form of Vopěnka's principle, so it is a restatement, not a new consequence:
  - The ordinal-sequence form is in the classical literature: for every Ord-indexed sequence of structures there are α < β and an (elementary) embedding M_α → M_β (Solovay–Reinhardt–Kanamori; Kanamori, *The Higher Infinite*, §24).
  - Adámek–Rosický(–Trnková) prove that VP is equivalent to "Ord cannot be fully embedded into Graphs". They also phrase it as a statement about ordinal-indexed sequences of graphs with no maps going forward. The hypothesis card itself lists this as the "If true" consequence and marks it as known.
  - Narrowing it to graphs with induced embeddings changes little. The gadget proof (a self-loop on the order part, irreflexive adjacency on the graph part, and the order type giving the direction α ≤ β) is the routine coding argument used in those equivalence proofs.
  - So the hypothesis is used in its intended way, but the conclusion is a textbook special case or reformulation of VP. That falls under the "restatement or special case" exclusion. The only extras are Lean bookkeeping: Type 0 standing for a Vopěnka cardinal κ, and the hypothesis quantifying over arbitrary subsets of `BinStr`, not just definable classes. Neither is new mathematics.
- **Verdict:** not worth keeping as a new result. It is a faithful formalization of a known equivalent of VP.
- **Search:** "Vopenka principle equivalent ordinal sequence of graphs α<β embedding Adámek Rosický".

Sources:
- [Wikipedia: Vopěnka's principle](https://en.wikipedia.org/wiki/Vop%C4%9Bnka%27s_principle)
- [Weak Vopěnka's Principle does not imply Vopěnka's Principle (arXiv 1909.09333)](https://arxiv.org/pdf/1909.09333) – Lemma 1, the ordinal-indexed graph-sequence formulation of Adámek–Rosický–Trnková
- [The large cardinal strength of Weak Vopěnka's Principle (arXiv 1907.00284)](https://arxiv.org/pdf/1907.00284)
- [On colimits and elementary embeddings (arXiv 1202.5215)](https://arxiv.org/pdf/1202.5215)
- [FOM: Graphs vs. Ord](https://cs.nyu.edu/pipermail/fom/2013-March/017175.html)
