# In every ordinal-indexed family of graphs, one member embeds as an induced subgraph into another

- Hypothesis: #73 Vopenka's principle ([file](../../hypotheses/073-vopenka-s-principle.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [073-in-every-ordinal-indexed-family-of-graphs-one-member-embeds-try1.lean](073-in-every-ordinal-indexed-family-of-graphs-one-member-embeds-try1.lean)

## Result
Assign a simple graph G α to every ordinal α, with each vertex type in `Type`. Then there are two distinct ordinals α ≠ β such that G α is isomorphic to an induced subgraph of G β. Put another way, no ordinal-indexed family of graphs is an antichain under induced-subgraph embedding. Such a family has one index for every ordinal, so it is not set-sized.

## How it follows from the hypothesis
1. **Turning a graph into a structure.** Every graph G on V becomes a `binLang`-structure (`grStr`). Its single binary relation symbol is read as adjacency (`relOf`), so `R(x0, x1)` holds exactly when `G.Adj x0 x1`. This gives an ordinal-indexed family `grBin V G : Ordinal → BinStr`.
2. **From elementary embedding to graph embedding.** Any elementary embedding between two of these structures restricts to an ordinary embedding (`toEmbedding`). An embedding is injective and both preserves and reflects the relation. Applying `map_rel` to the relation symbol and the pair `![a, b]` shows that adjacency is preserved and reflected. That is exactly a `SimpleGraph.Embedding`, which is an induced embedding (`toGraphEmb`).
3. **Case: the family is injective.** Then its range S is not `Small.{0}`. If it were, the map from ordinals into S would be injective, so `small_of_injective` would make `Ordinal.{0}` small. That contradicts `not_small_ordinal`.
4. Vopenka's principle applied to S gives distinct members `grBin α ≠ grBin β` and an elementary embedding between them. Because the members are distinct, α ≠ β. Step 2 then turns the elementary embedding into the required graph embedding.
5. **Case: the family is not injective.** Then some α ≠ β give equal structures. Rewriting along that equality turns the identity elementary embedding (`ElementaryEmbedding.refl`) into one from G α's structure to G β's, and step 2 finishes.

## Why the hypothesis is needed
In Lean's universe hierarchy, `Type` behaves like V_κ for an inaccessible κ, and `Ordinal.{0}` behaves like κ. In those terms, the Result says that every κ-sequence of graphs from V_κ has an induced embedding between two different positions. That is a strong reflection property of κ, and being inaccessible does not give it. If κ is below the least cardinal of Vopenka strength, it is consistent that some κ-length sequence of rigid graphs has no embeddings between any two of them. The Hypothesis supplies exactly the missing embedding. The proof uses Vopenka's principle only on the class of graphs encoded as binary structures.

```lean
/-- Every ordinal-indexed family of simple graphs contains two distinct indices
such that the first graph is an induced subgraph of the second. -/
def Result : Prop :=
  ∀ (V : Ordinal.{0} → Type) (G : ∀ α, SimpleGraph (V α)),
    ∃ α β : Ordinal.{0}, α ≠ β ∧ Nonempty (SimpleGraph.Embedding (G α) (G β))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim matches Result. Both say there are distinct ordinals α ≠ β with an induced embedding (`SimpleGraph.Embedding`) of G α into G β, and every vertex type lives in `Type`. The claim says "one member embeds into another", so the embedding can go in either direction. Result allows that too, since it does not require α < β. Neither says more than the other.
- **From wild: no.** Result is just Vopenka's principle (VP) restricted to graphs. A graph is a structure with one binary relation, and any elementary embedding of those structures is in particular an induced embedding. So Result is the hypothesis applied to one kind of structure, which makes it a special case. The proof adds only bookkeeping:
  - Encoding the graphs as structures.
  - Checking that the range of an injective ordinal-indexed family is not small.
  - Handling a non-injective family with the identity embedding.

  The Lean result is not provable in ZFC, so it does depend on VP. But it depends on VP only as a special case, and on graphs it is essentially VP's own graph formulation. The "Why the hypothesis is needed" section only shows that Result is strong. It does not show that the derivation does any work.
- **Novelty: known.** Wikipedia's page on Vopěnka's principle (https://en.wikipedia.org/wiki/Vop%C4%9Bnka's_principle) lists these equivalent forms of VP:
  - In any proper class of simple directed graphs, two members have a homomorphism between them.
  - The category of ordinals cannot be fully embedded in the category of graphs. The hypothesis entry quotes this one itself as its "If true" consequence.
  - Elementary embeddings exist in any proper class of structures of a fixed signature.

  These come from Adámek–Rosický, *Locally Presentable and Accessible Categories*, Ch. 6. Result, "no Ord-indexed antichain of graphs under induced embedding", is a textbook-level variant of these. Keeping it adds nothing.
