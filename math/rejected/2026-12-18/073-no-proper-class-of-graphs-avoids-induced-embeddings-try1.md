# No proper class of graphs avoids induced embeddings

- Hypothesis: #73 Vopenka's principle ([file](../../hypotheses/073-vopenka-s-principle.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [073-no-proper-class-of-graphs-avoids-induced-embeddings-try1.lean](073-no-proper-class-of-graphs-avoids-induced-embeddings-try1.lean)

## Result
Let ι be any index type in `Type 1` that is not small. One example is `Ordinal.{0}`, the type of all ordinals. Let G be any family of directed graphs indexed by ι, where each graph is a type in `Type` with a binary relation on it. Then there are two different indices i ≠ j such that the graph at i is isomorphic to an induced subgraph of the graph at j. In other words, there is an injective map f with R_i(a, b) ↔ R_j(f a, f b) for all a and b.

Put another way, no proper class of graphs is pairwise incomparable under induced embeddings. This holds even when the class is given as an arbitrary family, which may repeat graphs or list the same graph on different carriers.

## How it follows from the hypothesis
1. Each graph (α, R) becomes a `binLang`-structure `toBin (α, R)`. The language has no function symbols, and its single binary relation symbol is read as R.
2. Let S be the class of all `toBin (G o)` for o in ι.
3. **Case 1: S is small.** Consider the map ι → S sending o to `toBin (G o)`. It cannot be injective, because then ι would be small (`small_of_injective`). So there are i ≠ j with `toBin (G i) = toBin (G j)`. Rewriting the identity elementary embedding along this equality gives an elementary embedding from `toBin (G i)` to `toBin (G j)`.
4. **Case 2: S is not small.** Vopenka's principle gives two distinct members A = `toBin (G i)` and B = `toBin (G j)`, together with an elementary embedding φ : A → B. Since A ≠ B, also i ≠ j.
5. In both cases we have i ≠ j and an elementary embedding φ. The map φ is injective. Applying `map_rel` to the relation symbol and the vector ![a, b] gives R_j(φ a, φ b) ↔ R_i(a, b), because `toBin` interprets the symbol as R. So φ is the required induced embedding.

## Why the hypothesis is needed
A non-small ι in `Type 0` plays the role of a proper class, for example all ordinals. If Vopenka's principle fails, there is a proper class of relational structures, indexed by ordinals, none of which embeds into another. So the foundations alone cannot prove the statement. What it says is that a proper class of graphs cannot be completely diverse under embeddings, and that is the large-cardinal content of the hypothesis. Case 1 is only a formal step from families to classes. All the real work happens in Case 2, which uses the hypothesis.

```lean
/-- Every non-small family of directed graphs (types with a binary relation) contains
two distinct indices whose graphs are related by an induced embedding. -/
def Result : Prop :=
  ∀ (ι : Type 1), ¬ Small.{0} ι → ∀ G : ι → (Σ α : Type, α → α → Prop),
    ∃ i j : ι, i ≠ j ∧ ∃ f : (G i).1 → (G j).1, Function.Injective f ∧
      ∀ a b, (G i).2 a b ↔ (G j).2 (f a) (f b)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English says the same thing as `Result`. For any non-small index type ι in `Type 1` and any family of `Type`-carried graphs indexed by ι, there are i ≠ j and an injective map that both preserves and reflects the relation, which is an induced embedding. The extra remarks (families may repeat graphs, and ι = `Ordinal.{0}` is an example) are accurate and claim nothing beyond `Result`.
- **From the wild part.** `Result` is only a direct weakening of the hypothesis. On binary-relation structures, an elementary embedding is already an injective map that preserves and reflects the relation. So `Result` just takes the formal hypothesis, swaps "set of `BinStr`" for "indexed family", and forgets the extra elementarity. Case 1, where S is small, is pigeonhole bookkeeping. Case 2 restates the hypothesis. No new mathematics links the wild part to the conclusion. `Result` is also equivalent to Vopěnka's principle by a known equivalence. Every induced embedding is a homomorphism, so `Result` implies "every proper class of graphs has two members with a homomorphism between them". The Wikipedia page lists that statement as equivalent to VP. So `Result` is a restatement of the hypothesis, or a special case of it, not a consequence that depends on it in any interesting way.
- **Novelty.** This is textbook material. Wikipedia's own definition of VP is stated for proper classes of binary relations, with elementary embeddings. The page also gives the graph/homomorphism form and "Ord cannot be fully embedded in Gra" as equivalents. The standard reference is Adámek–Rosický, *Locally Presentable and Accessible Categories*, Ch. 6, which covers VP via rigid classes and full embeddings of graphs. Source checked: https://en.wikipedia.org/wiki/Vop%C4%9Bnka's_principle
- **Verdict: not worth keeping.** It is a correctly formalized but trivial corollary of the hypothesis, and it is equivalent to a well-known formulation of that hypothesis.
