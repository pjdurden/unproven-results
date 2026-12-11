# In any family with one graph on every infinite cardinal, some graph is an induced subgraph of a larger one

- Hypothesis: #73 Vopenka's principle ([file](../../hypotheses/073-vopenka-s-principle.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [073-in-any-family-with-one-graph-on-every-infinite-cardinal-some-try1.lean](073-in-any-family-with-one-graph-on-every-infinite-cardinal-some-try1.lean)

## Result
Suppose that for every cardinal κ (of Lean's base universe) we choose a simple graph G(κ) whose vertex set has exactly κ elements. Then there are cardinals κ and μ with ℵ₀ ≤ κ < μ such that G(κ) embeds into G(μ) as an induced subgraph. The embedding is injective and keeps both adjacency and non-adjacency.

The family can be chosen with no restriction at all, such as rigid graphs or graphs built to avoid one another, and it still cannot avoid every such comparability.

## How it follows from the hypothesis
1. Each graph G(κ) becomes a structure for the language with one binary relation, `graphStr`. The relation symbol is read as adjacency (`binRelMap`). Bundling it with the carrier `κ.out` gives a `BinStr` called `graphBin G κ`.
2. The map κ ↦ `graphBin G κ` is injective (`graphBin_inj`). Equal structures have equal carriers, and the cardinality of `κ.out` is κ.
3. The infinite cardinals form a set that is not bounded above. Any bound b is beaten by 2^max(b, ℵ₀), using Cantor's theorem (`infCards_not_bdd`).
4. So the class S of all `graphBin G κ` with κ infinite is not small. If it were small, step 2 would make the infinite cardinals small, and a small set of cardinals is bounded above. That contradicts step 3.
5. Applying the hypothesis to S gives infinite κ and μ, with distinct structures, and an elementary embedding f from the structure for κ into the structure for μ. Because the structures differ, κ ≠ μ.
6. An elementary embedding is injective, so #κ.out ≤ #μ.out, which means κ ≤ μ. Together with step 5, κ < μ.
7. An elementary embedding preserves the atomic formula R(x, y) in both directions (`map_rel`). By step 1 that formula means adjacency, so f is an injective map with Adj(f x, f y) ↔ Adj(x, y). That is an induced-subgraph embedding of G(κ) into G(μ).

## Why the hypothesis is needed
The adversary chooses the graphs. Comparability is not automatic: for finite sizes, cycles of different lengths are never induced subgraphs of each other. For infinite sizes, Lean's base theory is consistent with the base universe being as small as an inaccessible allows, where Vopěnka's principle fails. In that case one can choose graphs, one per infinite cardinal, that are pairwise non-embeddable. So this statement cannot be proved from Lean and Mathlib alone.

The hypothesis is used exactly once, on the class from step 4. The only reason that class counts as non-small is that there are unboundedly many infinite cardinals. The cardinality argument then forces the embedding to go from the smaller graph into the larger one.

```lean
/-- For every assignment of a simple graph on a vertex set of size κ to each cardinal κ,
some graph on an infinite cardinal is an induced subgraph of the graph on a strictly
larger cardinal. -/
def Result : Prop :=
  ∀ G : (κ : Cardinal.{0}) → SimpleGraph κ.out,
    ∃ κ μ : Cardinal.{0}, Cardinal.aleph0 ≤ κ ∧ κ < μ ∧
      Nonempty (SimpleGraph.Embedding (G κ) (G μ))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**1. MATCH.** The English and the Lean agree. The Lean `Result` gives a graph to every cardinal, including the finite ones. But it only asks for ℵ₀ ≤ κ < μ, so μ is infinite too and the finite graphs never matter. That makes it the same as "one graph per infinite cardinal; some graph is an induced subgraph of a strictly larger one." `SimpleGraph.Embedding` is injective and keeps adjacency in both directions, so "induced subgraph" is the right reading. The English claims nothing extra.

**2. FROM_WILD: NO.** The result is a special case of Vopěnka's principle, written out for one concrete class:
- The class is the obvious one: the cardinal-indexed family {G(κ)}. The hypothesis is used exactly once on it.
- The rest is routine:
  - A graph is a structure with one binary relation, so turning G(κ) into such a structure is just repackaging.
  - The class is not set-sized because the cardinals are unbounded, which is the standard Cantor argument.
  - The embedding must go from the smaller graph to the larger one, because it is injective.
  - An elementary embedding preserves the relation and its negation, which gives an induced embedding.
- Nothing is added beyond the principle itself. It is the standard graph form of Vopěnka ("for every proper class of graphs, one maps into another"), restricted to a family with one graph per cardinal and specialised to induced embeddings.
- It is not provable in ZFC (assuming Vopěnka is consistent), so the hypothesis is genuinely needed. But the use is a direct instance, not a new consequence.
- The "If true" consequence listed with the hypothesis is the Adámek–Rosický–Trnková theorem: the category of ordinals cannot be fully embedded in the category of graphs. This Result does not prove that. It is a weaker, almost word-for-word restatement of the principle.

**3. NOVELTY: KNOWN.** I ran one search: "Vopěnka's principle equivalent proper class of graphs one is induced subgraph of another embedding". The graph forms of Vopěnka are standard:
- Wikipedia lists "for every proper class of simple directed graphs, two members have a homomorphism between them" as an equivalent.
- Wilson states "for every proper class of graphs there is a non-identity homomorphism among the graphs in that class."
- Harvey Friedman, in a 2012 FOM post, says his Graph Embedding Principle is equivalent to Vopěnka's principle.
- The Adámek–Rosický book (Locally Presentable and Accessible Categories, ch. 6) covers the full-embedding form. I'm citing that from memory; the search did not open it.

The search found nothing stating the induced-subgraph, one-graph-per-cardinal version word for word. Still, it is an immediate instance of the principle applied to structures with one binary relation, which is how the hypothesis itself is stated. Not worth keeping.

Sources:
- [Vopěnka's principle – Wikipedia](https://Www.Wikipedia.org/wiki/Vop%C4%9Bnka%27s_principle)
- [Wilson, Weak Vopěnka's Principle does not imply Vopěnka's Principle (arXiv 1909.09333)](https://arxiv.org/pdf/1909.09333)
- [Wilson, The large cardinal strength of Weak Vopěnka's Principle (arXiv 1907.00284)](https://arxiv.org/pdf/1907.00284)
- [Friedman, FOM 503: Proper Classes of Relations](https://cs.nyu.edu/pipermail/fom/2012-October/016739.html)
