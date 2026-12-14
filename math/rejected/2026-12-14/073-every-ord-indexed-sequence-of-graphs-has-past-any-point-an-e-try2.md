# Every Ord-indexed sequence of graphs has, past any point, an earlier term embedding as an induced subgraph into a later one

- Hypothesis: #73 Vopenka's principle ([file](../../hypotheses/073-vopenka-s-principle.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [073-every-ord-indexed-sequence-of-graphs-has-past-any-point-an-e-try2.lean](073-every-ord-indexed-sequence-of-graphs-has-past-any-point-an-e-try2.lean)

## Result
Let `(G_α)` be a family of simple graphs indexed by all the ordinals, where each `G_α` has a set-sized vertex type. Then for every ordinal `γ` there are ordinals `γ ≤ α < β` and an injective map from the vertices of `G_α` to the vertices of `G_β` that preserves adjacency and also preserves non-adjacency. So `G_α` is isomorphic to an induced subgraph of `G_β`.

In other words, no ordinal-length sequence of graphs can avoid having some term embed into a later term. This also holds for the tail past any `γ`.

## How it follows from the hypothesis
1. **Coding.** For each ordinal `α`, build a binary structure `code α`. Its carrier is the disjoint union `V_α ⊕ α.ToType`. On the graph part the relation is adjacency in `G_α`. On the ordinal part it is `≤`. No two elements from different parts are related.
2. **The relation carries over.** An elementary embedding `φ : code α → code β` preserves the relation and also reflects it (`map_rel`).
3. **The two parts stay separate.** In any coded structure, an element is related to itself exactly when it is in the ordinal part. This is because `≤` is reflexive and simple graphs have no loops. With step 2, this means `φ` sends ordinal points to ordinal points and vertices to vertices.
4. **Direction.** On the ordinal part, `φ` is an order embedding `α.ToType ↪o β.ToType`. So `α ≤ β`, by `type_le_iff'` and `type_toType`.
5. **Graph embedding.** On the graph part, `φ` is injective and preserves and reflects adjacency. So it is a `SimpleGraph.Embedding` from `G_α` into `G_β`.
6. **The coding is injective.** If `code α = code β`, the identity map gives elementary embeddings in both directions. Step 4 then gives `α ≤ β ≤ α`, so `α = β`.
7. **A proper class.** Because `code` is injective, its range being small would make `Ordinal.{0}` small. That contradicts `not_small_ordinal`.
8. **Apply Vopěnka's principle.** It gives `code α ≠ code β` with an elementary embedding from the first into the second. Step 4 gives `α ≤ β`, and the two are distinct, so `α < β`. Step 5 gives the graph embedding.
9. **Tails.** To get indices past `γ`, apply steps 1 to 8 to the shifted family `G_{γ+α}`. This works because `γ ≤ γ+α` and `α ↦ γ+α` is strictly increasing.

## Why the hypothesis is needed
Vopěnka's principle only says that two distinct members of a proper class are joined by an elementary embedding. It does not say which way the embedding goes. It also says nothing about graph embeddings between arbitrary graphs. Both conclusions come from the coding:
- The ordinal tag forces the embedding to go forward, from a smaller index to a larger one.
- The split between elements related to themselves and elements not related to themselves lets us recover the graph part.

Without the hypothesis there is no reason the result should hold. ZFC does not rule out a proper class of graphs in which no graph embeds into a different one. Indexing such a class by the ordinals would make `Result` fail already at `γ = 0`. So the statement goes beyond what ZFC can be expected to prove, and here it comes from the large-cardinal strength of the principle.

```lean
/-- For every ordinal-indexed family of simple graphs and every ordinal `γ`, some
member at an index `α ≥ γ` embeds as an induced subgraph into a member at a later index. -/
def Result : Prop :=
  ∀ (V : Ordinal.{0} → Type) (G : ∀ α, SimpleGraph (V α)) (γ : Ordinal.{0}),
    ∃ α β : Ordinal.{0}, γ ≤ α ∧ α < β ∧ Nonempty (SimpleGraph.Embedding (G α) (G β))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim says what `Result` says and nothing more: for any Ord-indexed family of set-sized simple graphs and any γ, there are γ ≤ α < β with an induced (adjacency- and non-adjacency-preserving) injective embedding G_α ↪ G_β. One modelling caveat: "Ord" is `Ordinal.{0}` and "proper class" means not `Small.{0}` inside `Type 1`. So the Lean `Hypothesis` is really Vopěnka's principle relative to a universe (something like a Vopěnka-cardinal statement), not class-theoretic VP. `Result` is relativized in the same way, so the English and the Lean still agree.
- **From the wild part: NO.** `Result` does need large-cardinal strength and is not a ZFC theorem. But it is a textbook special case or reformulation of Vopěnka's principle, so the hypothesis is not doing anything new here:
  - The standard equivalent form, in Jech's *Set Theory* chapter 20 and in Adámek–Rosický's *Locally Presentable and Accessible Categories* chapter 6, is: for every Ord-sequence of structures ⟨M_α⟩ of the same type there are α < β with an elementary embedding M_α → M_β.
  - `Result` is that statement restricted to graphs, with "elementary embedding" weakened to "induced embedding" and a tail condition added. The tail condition is trivial: reindex to γ+α.
  - The derivation is the usual one. Code each graph together with its ordinal index into one binary structure so the embedding has to go forward, then split the two parts by reflexivity. Both are standard tricks.
  - The equivalent graph form, "Ord cannot be fully embedded into Gra", is already listed on Wikipedia and in Adámek–Rosický–Trnková 1988.
  - This is a restatement or weakening of a known equivalent form, not a new consequence of the wild hypothesis.
- **Novelty: known.** Searched for "Vopěnka's principle equivalent ordinal sequence of graphs embedding G_α into G_β α<β full embedding Ord into Gra". The searches confirm the Ord-sequence-of-graphs formulation is standard. The induced-embedding variant comes straight from the Jech-style elementary-embedding Ord-sequence form.
  - https://en.wikipedia.org/wiki/Vop%C4%9Bnka%27s_principle (lists "Ord cannot be fully embedded in the category of graphs")
  - https://arxiv.org/pdf/1909.09333 (Wilson; restates the Adámek–Rosický–Trnková graph-sequence form of VP)
  - https://arxiv.org/pdf/1907.00284 (Wilson; sequence-of-graphs formulations of weak VP)
  - https://cs.nyu.edu/pipermail/fom/2013-March/017175.html (FOM discussion "Graphs vs. Ord")
- **Verdict:** not worth keeping. The result is correct and matches its English description, but it is a known special case of a standard equivalent of Vopěnka's principle.
