# Graphs indexed by cardinals: past some point, each one is an induced subgraph of a later one

- Hypothesis: #73 Vopenka's principle ([file](../../hypotheses/073-vopenka-s-principle.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [073-graphs-indexed-by-cardinals-past-some-point-each-one-is-an-i-try2.lean](073-graphs-indexed-by-cardinals-past-some-point-each-one-is-an-i-try2.lean)

## Result

Let G_κ be a simple graph for each cardinal κ. The vertex sets V_κ can be any sets. Then there is a cardinal γ with this property: for every κ ≥ γ there is a strictly larger μ > κ such that G_κ is an induced subgraph of G_μ.

So from some point on, every graph in the sequence appears again inside a strictly later graph. The vertex sets have no size conditions, and the embedding always goes forward in the index order.

## How it follows from the hypothesis

1. **Tagged structures.** For each cardinal κ, `tagStr` builds a structure H_κ with one binary relation, on the disjoint union V_κ ⊕ κ.out.
   - Two vertices a, b are related exactly when a = b or a is adjacent to b in G_κ. So every vertex has a loop.
   - Points of the tag part κ.out are related to nothing.
2. **The relation is preserved.** An elementary embedding preserves and reflects the atomic formula of the relation (`tag_rel_iff`, `tag_rel_iff'`).
3. **Loops keep the two parts apart.** A point has a loop exactly when it is a vertex. Loops are preserved and reflected, so an embedding H_κ → H_μ sends vertices to vertices and tag points to tag points (`inl_of_loop`, `inr_of_not_loop`).
4. **The tag fixes the direction.** On the tag parts the embedding is an injection κ.out → μ.out. Since #κ.out = κ, this gives κ ≤ μ.
5. **The vertex part gives an induced embedding.** On the vertices the embedding is injective. Comparing the relation on pairs of distinct vertices shows that adjacency is preserved and reflected. So G_κ embeds into G_μ as an induced subgraph (`extract`).
6. **Bad indices are unbounded.** Call κ *bad* if G_κ embeds into no G_μ with μ > κ. If the Result fails, there is a bad cardinal above every cardinal (`hbad`).
7. **The bad class is not set-sized.** Suppose the class of H_κ with κ bad were small. Then the sum c of the sizes of their carriers bounds every one of those sizes. But some bad κ satisfies κ ≥ 2^c > c, and H_κ has at least κ points. That is a contradiction.
8. **Apply the hypothesis.** Vopěnka's principle applied to this class gives bad κ ≠ μ and an elementary embedding H_κ → H_μ. By steps 4 and 5, κ < μ and G_κ is an induced subgraph of G_μ. This contradicts κ being bad.

## Why the hypothesis is needed

- **ZFC cannot prove the Result.** If Vopěnka's principle fails, there is a proper class of graphs in which no member embeds into another. List that class along the cardinals. Then every index is bad, and the Result fails. ZFC does not prove Vopěnka's principle (if ZFC is consistent), so it cannot prove the Result either.
- **The Result is not a direct instance of the principle.** The principle is applied to a class built for this purpose: only the bad indices, with each graph tagged by a set the size of its index. The conclusion is about every index past some threshold, not about one pair of members.
- **The tag is what makes it work.** On its own, the principle gives an embedding between two members in an unknown direction. The size tag forces the embedding to go forward. Running the argument on the bad class turns one embedding into a statement about all large indices.

```lean
/-- For every sequence of simple graphs indexed by the cardinals (with arbitrary vertex
types), there is a cardinal γ such that every graph with index at least γ is an induced
subgraph of a graph with strictly larger index. -/
def Result : Prop :=
  ∀ (V : Cardinal.{0} → Type) (G : ∀ κ, SimpleGraph (V κ)),
    ∃ γ : Cardinal.{0}, ∀ κ : Cardinal.{0}, γ ≤ κ →
      ∃ μ : Cardinal.{0}, κ < μ ∧ Nonempty (SimpleGraph.Embedding (G κ) (G μ))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English text says what the Lean `Result` says and nothing more. `V : Cardinal.{0} → Type` means the vertex sets can be any sets. `SimpleGraph.Embedding` is an induced embedding: it preserves and reflects adjacency and is injective. The quantifiers match too: ∃γ, then ∀κ ≥ γ, then ∃μ > κ. "Proper class" is read relative to universe 0 (`¬ Small.{0}`), and the cardinals are `Cardinal.{0}`. That reading is the same on both sides, so it causes no mismatch.
- **FROM_WILD.** `Result` does need large-cardinal strength, since ZFC + ¬VP refutes it. But it is essentially a restatement of Vopěnka's principle (VP), not a new consequence of it.
  - **The converse holds directly.** Given any proper class of graphs, list it injectively along the cardinals and apply `Result`. You get two distinct members, one an induced subgraph of the other. That is a known equivalent form of VP for graphs; Adámek–Rosický, *Locally Presentable and Accessible Categories*, §6.A, phrases it as there being no rigid proper class of graphs. So `Result` ⇔ VP, which makes it a reformulation.
  - **The proof uses only standard steps.** Tagging each structure with its index to force the embedding forward, and applying VP to the class of bad indices, are the usual tricks. They give the textbook equivalent: "for every Ord-indexed sequence ⟨M_α⟩ there are α < β with M_α ≺-embedding into M_β" (Kanamori, *The Higher Infinite*, §24). The "from some point on, for every κ" strengthening is also a routine corollary: the bad indices form a set because of VP itself. Nothing in the proof goes beyond unwinding the principle for one structure type and one ordering.
  - **The hypothesis card says as much.** Its "If true" line is exactly the Adámek–Rosický equivalence (Ord does not fully embed into Gra), which this result is a close variant of.
- **NOVELTY.** I ran one search. It confirmed the Adámek–Rosický equivalence (Ord cannot be fully embedded into the category of graphs) and the homomorphism form for proper classes of graphs. It did not turn up the exact "eventually every index embeds forward, as an induced subgraph" wording. Still, the ordinal-sequence form and the bad-class argument are standard folklore, so I'm marking it KNOWN.
- **Verdict:** not worth keeping. It is a repackaged equivalent of VP, not a new consequence of it.

Sources:
- [Vopěnka's principle (Wikipedia)](https://Www.Wikipedia.org/wiki/Vop%C4%9Bnka%27s_principle)
- [arXiv 2012.11202](https://www.arxiv.org/pdf/2012.11202)
- [Weak Vopěnka's Principle does not imply Vopěnka's Principle (arXiv 1909.09333)](https://arxiv.org/pdf/1909.09333.pdf)
- [Cambridge core reader, citing AR94 §6.A](https://www.cambridge.org/core/product/B95D82A33C8D715E042F24CE73CF2361/core-reader)
