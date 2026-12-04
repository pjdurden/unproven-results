# Among any proper class of graphs, one is an induced subgraph of another

- Hypothesis: #73 Vopenka's principle ([file](../../hypotheses/073-vopenka-s-principle.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [073-among-any-proper-class-of-graphs-one-is-an-induced-subgraph-try1.lean](073-among-any-proper-class-of-graphs-one-is-an-induced-subgraph-try1.lean)

## Result
Take any collection of simple graphs, each with a vertex set in the base universe, that is too large to be a set. Then the collection contains two different graphs G and H and an induced-subgraph embedding of G into H. This is an injective map on vertices such that two vertices are adjacent in H exactly when they were adjacent in G.

## How it follows from the hypothesis
1. Each graph `(V, G)` becomes a binary-relation structure `toBin (V, G)` on `V`. The helper `relOf` reads the relation symbol as `G.Adj`.
2. The map `ofBin` turns a structure back into a graph by applying `SimpleGraph.fromRel` to the interpreted relation. Adjacency is symmetric and irreflexive, so `fromRel G.Adj = G` and therefore `ofBin (toBin p) = p` (`ofBin_toBin`). So `toBin` is injective.
3. Let `S` be a class of graphs that is not small. Then its image `toBin '' S` is not small either. If the image were small, the injective map `S → toBin '' S` would make `S` small (`small_of_injective`).
4. Vopenka's principle applied to `toBin '' S` gives two distinct members `toBin p` and `toBin q` with `p, q ∈ S`, and an elementary embedding `f` from the first to the second. Since the two structures are distinct, `p ≠ q`.
5. An elementary embedding is injective, and it preserves and reflects every atomic relation (`ElementaryEmbedding.map_rel`). Applying this to the relation on the pair `![a, b]` gives `q.2.Adj (f a) (f b) ↔ p.2.Adj a b`. So `f` is an induced-subgraph embedding `p.2 ↪g q.2` (`embOf`).

## Why the hypothesis is needed
Result is the graph form of Vopenka's principle. ZFC cannot prove it: it fails whenever there is a proper class of graphs no two of which embed into each other. The graph form has the same large-cardinal strength as the original principle, so if ZFC is consistent it cannot prove Result. Counting does not settle it either. The members of a proper class can be pairwise non-isomorphic and rigid, so getting an embedding needs the reflection that Vopenka's principle provides. The proof carries that principle over from arbitrary binary structures to Mathlib's `SimpleGraph` and its induced embeddings.

```lean
/-- Interpretation of the single binary relation symbol by a graph's adjacency. -/
def relOf {V : Type} (G : SimpleGraph V) : ∀ {n : ℕ}, BinRel n → (Fin n → V) → Prop
  | _, BinRel.rel, xs => G.Adj (xs 0) (xs 1)

/-- A graph viewed as a binary-relation structure. -/
def toBin (p : Σ V : Type, SimpleGraph V) : BinStr where
  carrier := p.1
  str :=
    { funMap := fun f => Empty.elim f
      RelMap := fun r xs => relOf p.2 r xs }

/-- Any proper class of simple graphs contains two distinct graphs, one of which
is an induced subgraph of the other. -/
def Result : Prop :=
  ∀ S : Set (Σ V : Type, SimpleGraph V), ¬ Small.{0} (↥S) →
    ∃ A ∈ S, ∃ B ∈ S, A ≠ B ∧ Nonempty (SimpleGraph.Embedding A.2 B.2)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim says what Result says. "Vertex set in the base universe" corresponds to `V : Type`, i.e. Type 0. "Too large to be a set" corresponds to `¬ Small.{0}`. "Two different graphs" corresponds to `A ≠ B` on the Σ-pair. "Induced-subgraph embedding" corresponds to `SimpleGraph.Embedding`, which is injective and both preserves and reflects adjacency. The English claim adds nothing beyond Result.
- **From the wild part.** No. Result is a direct special case of the hypothesis. Simple graphs are a subclass of binary-relation structures. The proof only does the routine work: `toBin` is injective, so a class that is not small has an image that is not small. An elementary embedding preserves and reflects atomic formulas, so it is an induced embedding. All the large-cardinal content goes straight from the hypothesis to Result. Nothing new is proved. The "why the hypothesis is needed" section says this outright: "Result is the graph form of Vopenka's principle." That makes it a restatement or special case, which the rules count as NO. The result is weaker than the hypothesis. It drops elementarity and keeps only atomic preservation. The extra structure the hypothesis provides is thrown away.
- **Also off-target.** The proof does not touch the hypothesis's advertised consequence, that the category of ordinals cannot be fully embedded in the category of graphs.
- **Novelty.** This is a standard equivalent form of Vopěnka's principle. The graph and homomorphism versions are on Wikipedia and in Adámek–Rosický, *Locally Presentable and Accessible Categories*, §6. Harvey Friedman's "Graph Embedding Principle" is stated to be equivalent to VP. It asks for one member of a proper class of graphs to embed into another, which is essentially this induced-embedding statement. Wilson's papers repeat the "non-identity homomorphism in every proper class of graphs" form. The search did not turn up the exact words "induced subgraph", but the content is folklore.
- **Searches.** One standard search: "Vopenka's principle equivalent proper class of graphs one is induced subgraph of another".
- **Verdict.** Not worth keeping. It is a known special case of the hypothesis, wired through Mathlib.

Sources:
- [Vopěnka's principle – Wikipedia](https://en.wikipedia.org/wiki/Vop%C4%9Bnka%27s_principle)
- [Friedman, FOM 503: Proper Classes of Relations](https://cs.nyu.edu/pipermail/fom/2012-October/016739.html)
- [Wilson, Weak Vopěnka's Principle does not imply Vopěnka's Principle (arXiv:1909.09333)](https://arxiv.org/pdf/1909.09333)
- [Wilson, The large cardinal strength of Weak Vopěnka's Principle (arXiv:1907.00284)](https://arxiv.org/pdf/1907.00284)
