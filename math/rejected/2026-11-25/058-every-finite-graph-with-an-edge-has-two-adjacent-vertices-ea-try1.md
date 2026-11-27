# Every finite graph with an edge has two adjacent vertices, each lying in at most half of the maximal independent sets

- Hypothesis: #58 Union-closed sets conjecture ([file](../../hypotheses/058-union-closed-sets-conjecture.md), [Lean](../../formal/H058.lean))
- Date: 2026-11-25
- Status: REJECTED
- Lean: [058-every-finite-graph-with-an-edge-has-two-adjacent-vertices-ea-try1.lean](058-every-finite-graph-with-an-edge-has-two-adjacent-vertices-ea-try1.lean)

## Result
Let G be any finite simple graph with at least one edge. Then G has an edge uv such that u belongs to at most half of the maximal independent sets of G, and so does v. No bipartiteness is assumed.

This revision repairs the two reported errors, in `exists_rare` and in step `c2` of `reverse`, and the two linter warnings. The statement is unchanged. The revised code has not been recompiled, because no Lean tool was available here.

## How it follows from the hypothesis
1. Call a vertex rare if it lies in at most half of the maximal independent sets. Adjacent vertices never share an independent set, so every edge has at least one rare end (`rare_or`).
2. Suppose the edges of G all cross between P and its complement. A maximal independent set S is determined by S ∩ P (`mis_subset`). So S ↦ P \ S is injective on maximal independent sets.
3. The family {P \ S} is union-closed (`miss_union`). Given S and T, extend P ∩ S ∩ T by all vertices outside P with no neighbour in S ∩ T. The result is again a maximal independent set, and it realises the union.
4. If there is an edge, the family is not {∅}. The hypothesis gives an element a in at least half of the sets P \ S. Such an a lies in P and is rare. Hence P contains a rare vertex (`exists_rare`).
5. Suppose no edge has two rare ends. By step 1, every edge has exactly one rare end, so "not rare" is one side of a 2-colouring of G. Step 4 applied to P = "not rare" gives a rare vertex that is not rare, a contradiction (`main`). This self-referential choice of P is what removes any bipartite assumption.

## Why the hypothesis is needed
Step 1 alone gives only one rare end per edge. Getting both ends rare is as strong as Frankl's conjecture, and `reverse` proves the conjecture back from Result. Given F, take the incidence graph between members of F and finitely many representative elements. Members of F inject into its maximal independent sets. Those avoiding an element b inject into the members containing b. Any edge with two rare ends contains a rare element vertex, and that element is in at least half of F.

```lean
/-- `S` is a maximal independent set of `G`: no two vertices of `S` are adjacent, and every
vertex outside `S` has a neighbour in `S`. -/
def IsMaxIndep {V : Type} (G : SimpleGraph V) (S : Set V) : Prop :=
  (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) ∧ ∀ v, v ∉ S → ∃ u ∈ S, G.Adj v u

/-- `v` lies in at most half of the maximal independent sets of `G`. -/
def Rare {V : Type} (G : SimpleGraph V) (v : V) : Prop :=
  2 * Set.ncard {S : Set V | IsMaxIndep G S ∧ v ∈ S} ≤ Set.ncard {S : Set V | IsMaxIndep G S}

/-- Every finite graph with an edge has an edge both of whose ends are rare. -/
def Result : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V),
    (∃ u v, G.Adj u v) → ∃ u v, G.Adj u v ∧ Rare G u ∧ Rare G v
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**Match.** The headline claim and the "Result" statement say what the Lean `Result` says: a finite simple graph with an edge has an edge uv, and both u and v lie in at most half of the maximal independent sets. `IsMaxIndep` is the standard notion, and `Rare` uses `ncard` on finite collections, so there are no junk values. Quantifying over `Type` (universe 0) is harmless for finite graphs. The English also says that `reverse` derives the hypothesis from `Result`. That is a side remark and not part of `Result`. The "errors repaired" and "not recompiled" text is bookkeeping.

**From wild.** This fails on "restatement or special case".
- `Result` is the known equivalent graph form of Frankl's conjecture. The submission says so itself: `reverse` proves the conjecture back from `Result`.
- The hypothesis is genuinely used and `Result` is as hard as Frankl. However, it is Frankl translated through a standard dictionary, not a new consequence.
- The "no bipartite assumption" feature adds no content. If "rare" and "not rare" do not give a 2-colouring, some edge already has two rare ends, with no conjecture needed. Non-bipartite graphs are therefore trivially true, and only the bipartite restatement carries weight.

**Novelty.** `Result` is the main conjecture of Bruhn, Charbit, Schaudt and Telle, "The graph formulation of the union-closed sets conjecture" (European J. Combin. 43, 2015; arXiv 2012).
- They prove Frankl's conjecture is equivalent to this: every finite non-trivial graph has two adjacent vertices, each in at most half of the maximal stable sets. They note that non-bipartite graphs are trivial.
- The Wikipedia page cited as the hypothesis's source also states this equivalence. It says every finite non-empty graph has two adjacent non-heavy vertices, and that this is automatic when the graph has an odd cycle.
- Follow-up work also studies this formulation.

**Searches.** I ran one web search, on the graph formulation with "two adjacent vertices", "at most half" and "maximal stable sets". I also fetched the arXiv abstract page and the Wikipedia page, and read both through summaries rather than in full. I did not read the full papers, and the last two links below were seen only as search results.

Sources:
- [arXiv 1212.4175 abstract](https://arxiv.org/abs/1212.4175)
- [arXiv 1212.4175 PDF](https://arxiv.org/pdf/1212.4175)
- [Wikipedia: Union-closed sets conjecture](https://en.wikipedia.org/wiki/Union-closed_sets_conjecture)
- [The journey of the union-closed sets conjecture](https://arxiv.org/pdf/1309.3297)
- [A Study On The Graph Formulation Of Union Closed Conjecture](https://arxiv.org/pdf/2409.02221)
