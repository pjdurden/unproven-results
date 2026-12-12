# Vopenka's principle gives infinite embedding chains in every ordinal-indexed family of graphs

- Hypothesis: #73 Vopenka's principle ([file](../../hypotheses/073-vopenka-s-principle.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [073-vopenka-s-principle-gives-infinite-embedding-chains-in-every-try2.lean](073-vopenka-s-principle-gives-infinite-embedding-chains-in-every-try2.lean)

## Result

Take any family of simple graphs indexed by the ordinals, with one set-sized graph G_α for each ordinal α, and any ordinal γ. Then there is a strictly increasing sequence of ordinals γ ≤ s(0) < s(1) < s(2) < ... such that for all i < j, G_{s(i)} embeds into G_{s(j)} as an induced subgraph.

So past any given point, the family contains an ω-chain of graphs, and each graph in the chain embeds into every later one. The proof first shows that the "dead ends" are bounded: the set of indices whose graph embeds into no later graph has an upper bound. Above that bound every graph embeds forward, so the chain can be built by repeated choice.

## How it follows from the hypothesis

1. **Encoding.** For each ordinal α, form the binary structure M_α on the disjoint union of α.ToType and V α. The relation is `≤` on the ordinal part and adjacency of G_α on the graph part. No edges run between the two parts. (`tagRel`, `relStr`, `famStr`)
2. **Elementary embeddings keep the relation in both directions.** If φ : A → B is an elementary embedding of binary structures, then R_B(φx, φy) ↔ R_A(x, y), and φ is injective. (`BinStr.R_map`)
3. **Decoding.** Let φ : M_α → M_β be an elementary embedding. Points of the ordinal part are reflexive (a ≤ a). Graph vertices are not, because graphs have no loops. So φ sends each part into the matching part. On the ordinal part, φ preserves ≤ in both directions, which gives an order embedding α ↪ β and hence α ≤ β. On the graph part, φ gives an induced embedding G_α ↪ G_β. (`ord_le_of_embedding`, `key`)
4. **The encoding is injective.** If M_α = M_β, the identity map is an elementary embedding both ways. Step 3 then gives α ≤ β and β ≤ α. (`emb_of_eq`, `famStr_inj`)
5. **Vopenka on unbounded classes.** Let C be an unbounded class of ordinals. If {M_α : α ∈ C} were small, then C would be small because of step 4, and so bounded. That is a contradiction. The Hypothesis therefore gives distinct M_α, M_β with α, β ∈ C and an elementary embedding M_α → M_β. Step 3 turns this into α < β and G_α ↪ G_β. (`exists_pair`)
6. **Dead ends are bounded.** Call α ≥ γ *bad* if G_α embeds into no later G_β. If the bad set were unbounded, step 5 applied to it would give a bad α that embeds into a later G_β, contradicting badness. So the bad set has an upper bound δ. (`badSet`)
7. **Building the chain.** Let ε = max(γ, δ+1). Every α ≥ ε has some β > α with G_α ↪ G_β. Choose such a β as nxt(α) and iterate from ε. The sequence is strictly increasing, and each graph embeds into the next. Composing these embeddings gives G_{s(i)} ↪ G_{s(j)} for all i < j. (`chainSeq`, `main`)

## Why the hypothesis is needed

ZFC alone cannot prove the Result. Take the least inaccessible κ, and let `Type 0` be V_κ. The standard ZFC construction of a proper class of rigid graphs, none of which embeds into another, then gives an ordinal-indexed family with no forward embedding at all. That already defeats the first step of the chain. In the proof, the Hypothesis is used in exactly one place, step 5. It is used twice: once to show that the dead ends are bounded, and once inside the general pair lemma. Without it, both the bounded-dead-ends step and the chain construction fail.

```lean
/-- For every ordinal-indexed family of simple graphs and every ordinal `γ`, there is a
strictly increasing `ω`-sequence of indices above `γ` along which each graph embeds
(as an induced subgraph) into every later one. -/
def Result : Prop :=
  ∀ (V : Ordinal.{0} → Type) (G : ∀ α, SimpleGraph (V α)) (γ : Ordinal.{0}),
    ∃ s : ℕ → Ordinal.{0}, StrictMono s ∧ γ ≤ s 0 ∧
      ∀ i j, i < j → Nonempty (SimpleGraph.Embedding (G (s i)) (G (s j)))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **Match.** The English statement says what `Result` says. The family is indexed by `Ordinal.{0}`, which is class-sized, and each `V α : Type` is a set-sized graph. For any γ there is a strictly increasing `s` with γ ≤ s 0, and `G (s i)` embeds as an induced subgraph into `G (s j)` for all i < j. The English claims nothing extra.
- **From the wild part: NO, because Result is essentially a restatement of the hypothesis.** Result does depend on Vopěnka's principle (VP). ZFC does not prove it: the Hedrlín–Pultr–Vopěnka construction gives a class of rigid graphs with no homomorphisms between distinct members, and it works inside V_κ. But Result is equivalent to VP. Forward: the bounded-dead-ends step plus building the chain by repeated choice is a routine argument that turns "some α < β has G_α ↪ G_β" into an ω-chain. Backward: apply Result to an injective ordinal-indexed family. That gives two members with an induced embedding between them, which is the known graph form of VP (Adámek–Rosický–Trnková; Wikipedia lists the version with homomorphisms between members of any proper class of graphs). So Result is a known equivalent of VP plus a routine ω-iteration. The proof's main content is the encoding into binary structures with an ordinal tag, which is the standard trick for making the class proper and the embeddings separate. It adds no new mathematics on top of the hypothesis. This is not a consequence whose truth rests on VP in an interesting way. It is VP in a different form. It might count as a nice formalization exercise, but not as a new result.
- **Novelty.** I found no source that states this exact ω-chain version. The nearby known equivalents are: Ord cannot be fully embedded into Gra (Adámek–Rosický–Trnková); every proper class of graphs has a homomorphism between two distinct members; and Wilson's sequence formulations for the weak and semi-weak principles. The ω-chain version follows from these by a standard argument and is probably folklore. I ran one search on the chain formulation and none on the folklore question.
- **Sources:** [Wikipedia – Vopěnka's principle](https://en.wikipedia.org/wiki/Vop%C4%9Bnka%27s_principle), [Wilson, Weak VP does not imply VP (arXiv 1909.09333)](https://arxiv.org/pdf/1909.09333), [Wilson, Large cardinal strength of Weak VP (arXiv 1907.00284)](https://arxiv.org/pdf/1907.00284), [FOM: Graphs vs. Ord](https://cs.nyu.edu/pipermail/fom/2013-March/017175.html), [Weak Vopěnka principle for definable classes (JSL)](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/B95D82A33C8D715E042F24CE73CF2361/S0022481222000421a.pdf/the-weak-vopenka-principle-for-definable-classes-of-structures.pdf)
