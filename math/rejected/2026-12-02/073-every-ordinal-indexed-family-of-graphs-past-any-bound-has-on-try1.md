# Every ordinal-indexed family of graphs, past any bound, has one member embedding as an induced subgraph into another

- Hypothesis: #73 Vopenka's principle ([file](../../hypotheses/073-vopenka-s-principle.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [073-every-ordinal-indexed-family-of-graphs-past-any-bound-has-on-try1.lean](073-every-ordinal-indexed-family-of-graphs-past-any-bound-has-on-try1.lean)

## Result
Let G be any family of simple graphs indexed by all ordinals, where the α-th graph lives on its own vertex type V α. Then for every ordinal γ there are two different ordinals α ≠ β, both at least γ, and an injective map from the vertices of G α to the vertices of G β that preserves and reflects adjacency. In other words, G α is isomorphic to an induced subgraph of G β.

So no family of graphs running through all ordinals can avoid induced embeddings, and this stays true after removing any initial segment. No assumption is made about the graphs (sizes, repetitions and so on), and they may be ordinary simple graphs rather than directed ones.

## How it follows from the hypothesis
1. Each simple graph H on W becomes a `binLang`-structure (`graphStr`): the single binary relation symbol is read as `H.Adj`. The family then becomes a map `famStr V G : Ordinal → BinStr`.
2. An elementary embedding between two such structures preserves and reflects the relation (`map_rel` on the pair `![a, b]`) and is injective. That makes it a `SimpleGraph.Embedding` (`emb_of_elem`).
3. Fix γ. Case A: `famStr V G` is not injective on `[γ, ∞)`. Then two different ordinals α, β ≥ γ give the same structure, and the identity is an elementary embedding between them.
4. Case B: it is injective on `[γ, ∞)`. Then the image class S is not small. If it were small, then `[γ, ∞)` would be small (it injects into S), and so would all of `Ordinal` (since δ ↦ γ + δ is injective into `[γ, ∞)`). That contradicts `not_small_ordinal`.
5. Apply Vopenka's principle to S. This gives two distinct members `famStr V G α` and `famStr V G β`, with α, β ≥ γ and an elementary embedding between them. They are distinct structures, so α ≠ β.
6. Step 2 turns the elementary embedding from step 3 or step 5 into an induced graph embedding G α ↪g G β.

## Why the hypothesis is needed
If Vopenka's principle fails, there is a proper class of graphs with no homomorphism between any two distinct members. This is the standard equivalent form recorded on the cited page. Standard gadget encodings of directed graphs into simple graphs keep this rigidity. Such a class is a proper class of pairwise non-isomorphic sets, so it can be listed injectively by the ordinals. Removing any initial segment of that list gives a counterexample to Result, because an induced embedding is in particular a homomorphism. Since failure of the principle is consistent with ZFC (for example, it fails in L), ZFC alone cannot prove Result. Inside the Lean proof, the principle is the only source of the embedding in Case B; Case A is pure bookkeeping.

```lean
def Result : Prop :=
  ∀ (V : Ordinal.{0} → Type) (G : ∀ o, SimpleGraph (V o)) (γ : Ordinal.{0}),
    ∃ α β : Ordinal.{0}, γ ≤ α ∧ γ ≤ β ∧ α ≠ β ∧
      Nonempty (SimpleGraph.Embedding (G α) (G β))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches the Lean statement. The Lean statement says: for every ordinal-indexed family of simple graphs and every bound γ, there are α ≠ β, both at least γ, with a `SimpleGraph.Embedding` (injective, preserves and reflects adjacency) from G α into G β. "G α is isomorphic to an induced subgraph of G β" says the same thing. The English does not claim more than that.
- **From wild: NO.** Result is just Vopěnka's principle restated for graphs indexed by the ordinals. It is a special case of the hypothesis and, in fact, equivalent to it. The proof's own "Why the hypothesis is needed" section argues the converse through the standard rigid-class form. So the hypothesis isn't driving a new conclusion. The Lean proof is bookkeeping: it reads graphs as `binLang`-structures, notes that an elementary embedding gives an induced graph embedding, and notes that an injective ordinal-indexed class is not small. All of the content is in the principle itself.
- **Known: yes.** The standard forms of VP include: no rigid proper class of graphs exists; and Ord does not fully embed into the category of graphs (Adámek–Rosický–Trnková, Lemma 1; Adámek–Rosický 1994, 6.A). The ordinal-indexed graph-sequence form appears directly in the literature. Result is a minor variant of these: induced embeddings instead of homomorphisms, plus "beyond any γ", which follows immediately by restricting to a tail of the ordinals. It is also weaker than the advertised "If true" consequence about full embeddings. It doesn't extend that consequence.
- **Verdict:** not worth keeping. It's a restatement of the hypothesis with a little encoding work.
- **Search:** "Vopěnka's principle equivalent proper class of graphs rigid no homomorphism Adámek Rosický full embedding ordinals graphs".

Sources:
- [Vopěnka's principle (Wikipedia)](https://Www.Wikipedia.org/wiki/Vop%C4%9Bnka%27s_principle)
- [Wilson, Weak Vopěnka's Principle does not imply Vopěnka's Principle (arXiv:1909.09333)](https://arxiv.org/pdf/1909.09333.pdf)
- [ar5iv version](https://ar5iv.labs.arxiv.org/html/1909.09333)
- [Wilson, The large cardinal strength of Weak Vopěnka's Principle (arXiv:1907.00284)](https://arxiv.org/pdf/1907.00284)
- [The weak Vopěnka principle for definable classes of structures (JSL)](https://www.cambridge.org/core/product/B95D82A33C8D715E042F24CE73CF2361/core-reader)
