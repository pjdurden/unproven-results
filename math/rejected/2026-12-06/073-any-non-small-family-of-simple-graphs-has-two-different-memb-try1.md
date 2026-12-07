# Any non-small family of simple graphs has two different members, one an induced subgraph of the other

- Hypothesis: #73 Vopenka's principle ([file](../../hypotheses/073-vopenka-s-principle.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [073-any-non-small-family-of-simple-graphs-has-two-different-memb-try1.lean](073-any-non-small-family-of-simple-graphs-has-two-different-memb-try1.lean)

## Result
Let `I : Type 1` be an index type that is not small, meaning `I` is not equivalent to any type in `Type 0`. For each `i`, let `G i` be a simple graph on a vertex type `V i : Type`. Then there are indices `i ≠ j` and an injective map from the vertices of `G i` to the vertices of `G j` that both preserves and reflects adjacency (a `SimpleGraph.Embedding`). So `G i` is isomorphic to an induced subgraph of `G j`. In other words, no family of graphs the size of a proper class can be "rigid", where rigid means that no member embeds as an induced subgraph into a different member.

## How it follows from the hypothesis
1. Turn each simple graph `G` on `V` into a `binLang`-structure `graphStr G`, reading the one binary symbol as `G.Adj` (via `adjRel`). Packaging `V` with this structure gives `toBinStr G : BinStr`.
2. `embedding_of_elem`: an elementary embedding `f` from `toBinStr G` to `toBinStr H` gives an induced embedding `G ↪g H`. Elementary embeddings are injective. Applying `map_rel` to the relation symbol at `![a, b]` and simplifying gives `H.Adj (f a) (f b) ↔ G.Adj a b`.
3. `elem_of_eq`: if two `BinStr`s are equal, there is an elementary embedding from one to the other. After `subst`, it is the identity.
4. Set `F i := toBinStr (G i)`. If `F` is not injective, there are `i ≠ j` with `F i = F j`. Steps 3 and 2 then give `G i ↪g G j`.
5. If `F` is injective, then `I` injects into `Set.range F`. If the range were small, `small_of_injective` would make `I` small, which contradicts the assumption. So the range is not small.
6. Apply the Hypothesis to `Set.range F`. It gives `F i ≠ F j` and an elementary embedding from `F i` to `F j`. Then `i ≠ j`, and step 2 turns the elementary embedding into a graph embedding.

## Why the hypothesis is needed
Vopenka's principle is equivalent to the statement that every proper class of graphs has two distinct members, one of which embeds into the other. Read `Type 0` as the universe of sets. The principle has large-cardinal strength, so if ZFC is consistent, ZFC does not prove it. In a model where the principle fails, there is a proper class of graphs with no embeddings between distinct members, and `Result` is false there. The Hypothesis is what makes step 6 work: without it, nothing produces a comparison map between two graphs that are actually different.

```lean
def Result : Prop :=
  ∀ (I : Type 1), ¬ Small.{0} I → ∀ (V : I → Type) (G : ∀ i, SimpleGraph (V i)),
    ∃ i j, i ≠ j ∧ Nonempty (SimpleGraph.Embedding (G i) (G j))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English says "two different members", and the detailed write-up makes clear this means indices i ≠ j, not graphs that are non-isomorphic or even unequal. That is exactly what Result says. A `SimpleGraph.Embedding` is an injective map that preserves and reflects adjacency, so it is an isomorphism onto an induced subgraph. The claim says no more than Result.
- **Why FROM_WILD is NO.** Result is just a special case of the Hypothesis. A simple graph is a binLang-structure. An elementary embedding is in particular an embedding that preserves and reflects the relation. The non-injective case is handled by the identity map. So the proof plugs graphs into Vopěnka's principle and forgets the extra structure: a direct instantiation plus a weakening. Result does rely on large-cardinal strength. In Lean's metatheory, Type 0 is something like V_κ for an inaccessible κ, and Result then says that κ behaves like a Vopěnka cardinal for graphs. ZFC plus inaccessibles does not prove that, so the hypothesis isn't decorative. But the rules say a special case or restatement counts as NO.
- **Novelty.** "There is no rigid proper class of graphs" is Vopěnka's original formulation of the principle. The equivalence with the general version is standard: Adámek–Rosický, *Locally Presentable and Accessible Categories*, §6, and Adámek–Rosický–Trnková. Result is the "⇒" direction of that textbook equivalence, phrased with induced embeddings. The "If true" line in the hypothesis (Ord does not fully embed into Graphs) is also a known equivalent, but Result doesn't prove that either.
- **Verdict.** Not worth keeping. It is a correct but routine instantiation of a known equivalent of the hypothesis.
- **Search:** "Vopěnka's principle equivalent proper class of graphs rigid no embedding Adámek Rosický".

Sources:
- [Vopěnka's principle (Wikipedia)](https://en.wikipedia.org/wiki/Vop%C4%9Bnka%27s_principle)
- [Wilson, Weak Vopěnka's Principle does not imply Vopěnka's Principle (arXiv 1909.09333)](https://arxiv.org/pdf/1909.09333)
- [Wilson, The large cardinal strength of Weak Vopěnka's Principle (arXiv 1907.00284)](https://arxiv.org/pdf/1907.00284)
- [Accessible categories, set theory, and model theory: an invitation (arXiv 1904.11307)](https://arxiv.org/pdf/1904.11307)
