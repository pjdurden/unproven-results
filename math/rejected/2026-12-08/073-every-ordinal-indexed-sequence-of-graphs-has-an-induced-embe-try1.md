# Every ordinal-indexed sequence of graphs has an induced embedding from an earlier term into a later one

- Hypothesis: #73 Vopenka's principle ([file](../../hypotheses/073-vopenka-s-principle.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [073-every-ordinal-indexed-sequence-of-graphs-has-an-induced-embe-try1.lean](073-every-ordinal-indexed-sequence-of-graphs-has-an-induced-embe-try1.lean)

## Result

Take any sequence of simple graphs (G_α), indexed by all ordinals α of the base universe. Then there are ordinals α < β such that G_α embeds into G_β as an induced subgraph. The map is injective and both preserves and reflects adjacency.

So graphs under induced embedding behave like a well-quasi-order along sequences of length Ord. Even ω-length sequences of graphs can be antichains (for example, finite cycles), so this property only shows up at the length of the whole universe.

## How it follows from the hypothesis

1. `relOf`, `strOf`, `markRel`, `markedStr`: for each ordinal α, build one binary-relation structure on `(G α).1 ⊕ α.ToType`. On the graph part the relation is adjacency. On the marker part it is the reflexive order `≤` of the well-order α. Between the two parts it is empty.
2. `relMap_marked`, `StrongHom`, `homOfElem`: an elementary embedding preserves and reflects the atomic relation, and it is injective. So it gives an injective map that preserves and reflects the relation.
3. `extract`: any such map sends graph vertices to graph vertices. A graph vertex has no loop, but every marker point is related to itself, and the map preserves and reflects loops. For the same reason it sends marker points to marker points. Restricted to the graph part, it is an induced embedding G_α ↪g G_β. Restricted to the marker part, it is an order embedding α.ToType ↪o β.ToType, and that order embedding gives α ≤ β.
4. `markedStr_inj`: if two coded structures are equal, the identity map gives maps in both directions. Step 3 then gives α ≤ β and β ≤ α, so α = β. The coding is therefore injective.
5. `main`: the range of the coding injects the ordinals, and the ordinals are not small, so the range is not small. Vopenka's principle gives two distinct members and an elementary embedding between them. Distinct members come from distinct ordinals α ≠ β. Steps 2 and 3 give α ≤ β, hence α < β, together with the induced graph embedding.

## Why the hypothesis is needed

Over ZFC, Vopenka's principle is known to be equivalent to this graph form: every proper class of graphs has two distinct members with a homomorphism between them. Result implies that graph form: list the class along the ordinals, and an induced embedding is in particular a homomorphism. So Result carries the full large-cardinal strength of Vopenka's principle.

Lean's base universe could be V_κ for an inaccessible κ that is not a Vopenka cardinal. In that case there is a κ-length family of graphs with no homomorphisms between distinct members, and Result fails. So Result cannot be proved without the hypothesis.

The ordinal marker in step 1 is what turns "some two members" into "an earlier term into a later one". The marker makes any embedding increase the ordinal index.

```lean
/-- In every ordinal-indexed sequence of simple graphs, some earlier graph
embeds as an induced subgraph into some later graph. -/
def Result : Prop :=
  ∀ G : Ordinal.{0} → Σ V : Type, SimpleGraph V,
    ∃ α β : Ordinal.{0}, α < β ∧ Nonempty (SimpleGraph.Embedding (G α).2 (G β).2)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English claim fits the Lean `Result`. Both say that for every sequence of simple graphs indexed by the ordinals in `Ordinal.{0}`, some α < β gives an injective map that preserves and reflects adjacency (`SimpleGraph.Embedding`, which is an induced embedding) from the graph at α into the graph at β. The English adds nothing beyond that. The "well-quasi-order along Ord-length sequences" remark is only commentary.
- **FROM_WILD ,  why NO:** `Result` does need Vopěnka-level strength. That part of the write-up is correct: it implies "no proper class of graphs without homomorphisms between distinct members", which is equivalent to Vopěnka's principle. But that is exactly why it fails the test. It is a known equivalent of the hypothesis, cut down to graphs and given an ordinal order.
  - The sequence form is textbook. Kanamori's *The Higher Infinite* (Exercise 24.19) states Vopěnka's principle as: for every "natural sequence" ⟨M_α⟩ there are α < β with an elementary embedding of M_α into M_β.
  - The graph form, "Ord cannot be fully embedded into graphs", is a standard equivalent due to Adámek–Rosický and Trnková–Pultr. The hypothesis entry itself lists it as the "If true" consequence.
  - The Lean proof is the usual coding trick. It makes a marked structure out of each graph plus the well-order α (using reflexive loops to keep the two parts apart), applies Vopěnka's principle once, and decodes. That is a direct instantiation that rewords the principle. It does not derive anything new from it.
- **NOVELTY:** I ran one search, for Vopěnka equivalents phrased with ordinal sequences, graphs and full embeddings of Ord. Sources:
  - [Wikipedia: Vopěnka's principle](https://en.wikipedia.org/wiki/Vop%C4%9Bnka%27s_principle) lists "Ord cannot be fully embedded in graphs" and the class-of-ordinals form.
  - [arXiv 2109.06079](https://arxiv.org/pdf/2109.06079) restates the principle through embeddings between elements of natural sequences, citing Kanamori 2008.
  - [arXiv 1606.03778](https://arxiv.org/pdf/1606.03778) and [arXiv 1101.2792](https://arxiv.org/pdf/1101.2792) give the version for proper classes of structures.

  The exact phrase "induced subgraph, earlier into later" did not appear in the search results. It is still a routine special case of those known equivalents.
- **Verdict:** not worth keeping. It is a known reformulation of Vopěnka's principle, not a new consequence of it.
