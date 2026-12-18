# Every proper class of groups has a member that embeds as a subgroup of another member

- Hypothesis: #73 Vopenka's principle ([file](../../hypotheses/073-vopenka-s-principle.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [073-every-proper-class-of-groups-has-a-member-that-embeds-as-a-s-try2.lean](073-every-proper-class-of-groups-has-a-member-that-embeds-as-a-s-try2.lean)

## Result

Take any family of groups $(G_i)_{i\in\iota}$ whose index type $\iota$ is not set-sized (that is, it is a proper class). Then there are two distinct indices $i\neq j$ and an injective group homomorphism $G_i\hookrightarrow G_j$. Put another way, no proper class of groups can be pairwise non-embeddable.

## How it follows from the hypothesis

1. **The encoding.** Each group $G$ is encoded as a directed graph $\mathrm{Enc}(G)$. Its vertex set is `Code G`, which has three kinds of vertices: element vertices $\mathrm{elt}(a)$, pair vertices $\mathrm{pair}(a,b)$ and product vertices $\mathrm{prod}(a,b)$. The edges are:
   - a loop at every element vertex;
   - $\mathrm{elt}(a)\to\mathrm{pair}(a,b)$;
   - $\mathrm{pair}(a,b)\to\mathrm{elt}(b)$;
   - $\mathrm{pair}(a,b)\to\mathrm{prod}(a,b)$;
   - $\mathrm{prod}(a,b)\to\mathrm{elt}(ab)$.

   The edge relation becomes a `binLang`-structure (`mkStr`, `encStr`).
2. **Elementary embeddings preserve and reflect edges.** An elementary embedding $e:\mathrm{Enc}(G)\to\mathrm{Enc}(H)$ is injective. It also preserves and reflects the edge relation (`relOf_emb`, `relOf_enc`, `hrel`).
3. **Element vertices go to element vertices.** Loops occur only at element vertices, and $e$ preserves loops. So $e(\mathrm{elt}(a))=\mathrm{elt}(\varphi(a))$ for a map $\varphi:G\to H$ (`loop_elt`, `hE`).
4. **Pair vertices go to pair vertices.** $e(\mathrm{pair}(a,b))$ has no loop. It receives an edge from $\mathrm{elt}(\varphi a)$ and sends one to $\mathrm{elt}(\varphi b)$. This forces $e(\mathrm{pair}(a,b))=\mathrm{pair}(\varphi a,\varphi b)$ (`pair_of`, `hP`).
5. **Product vertices go to product vertices.** $e(\mathrm{prod}(a,b))$ has no loop and receives an edge from $\mathrm{pair}(\varphi a,\varphi b)$. So it equals $\mathrm{prod}(\varphi a,\varphi b)$ (`prod_of`, `hQ`).
6. **$\varphi$ is an injective homomorphism.** The edge $\mathrm{prod}(a,b)\to\mathrm{elt}(ab)$ is carried to an edge, which gives $\varphi(ab)=\varphi(a)\varphi(b)$. Cancelling in $H$ gives $\varphi(1)=1$. $\varphi$ is injective because $e$ is. So $\varphi$ is an injective homomorphism (`decode`).
7. **Applying the hypothesis.** Suppose first that $i\mapsto\mathrm{Enc}(G_i)$ is not injective. Then two distinct indices have equal encodings, and the identity elementary embedding does the job (`emb_of_eq`). Otherwise the range of the encoding is not small: if it were, $\iota$ would be small by `small_of_injective`. Vopěnka's principle then gives distinct encodings $\mathrm{Enc}(G_i)\neq\mathrm{Enc}(G_j)$, so $i\neq j$, together with an elementary embedding between them. Step 6 turns that embedding into an injective homomorphism $G_i\to G_j$.

## Why the hypothesis is needed

The groups $G_i$ can be arbitrary and pairwise non-isomorphic. ZFC gives no reason for one of them to embed in another: there is no counting argument to fall back on, because isomorphism types of groups do not form a set. The statement says that no proper class of groups is rigid with respect to monomorphisms, and that is a large-cardinal-type property. In the argument above, the only source of an embedding between two genuinely different groups is the elementary embedding that Vopěnka's principle provides for the encoded graphs. The gadget then decodes that embedding into a group monomorphism.

```lean
/-- In every non-small family of groups, some member embeds (as a subgroup, via an
injective homomorphism) into a member with a different index. -/
def Result : Prop :=
  ∀ (ι : Type 1), ¬ Small.{0} ι → ∀ (G : ι → Type) [∀ i, Group (G i)],
    ∃ i j : ι, i ≠ j ∧ ∃ f : G i →* G j, Function.Injective f
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** `Result` quantifies over indexed families `G : ι → Type` with a non-small index, not over classes. Repeated groups make the family case trivial: if two indices name the same group, the identity map is the embedding. When the family has no repeats, it is exactly a proper class of groups. So `Result` is equivalent to the English claim, "every proper class of groups has a member that embeds as a subgroup of another member." Nothing extra is claimed.
- **FROM_WILD.** The hypothesis is really used, but only as a special case. In the literature, Vopěnka's principle is not tied to graphs. It applies to any proper class of structures of the same (finitary) type: one of them elementarily embeds into another. Using binary relations only is a convenient normal form, because every finitary signature can be coded into graphs. Groups are structures in a finitary signature. `Result` is therefore VP restricted to groups, with the conclusion weakened from "elementary embedding" to "injective homomorphism", which is the same thing as a substructure embedding for groups. The encoding (element, pair and product vertices) is the standard interpretation of a structure in graphs. It is bookkeeping, not mathematics. Without VP, no ZFC argument is in play, so the result rests entirely on a direct instance of the hypothesis. That makes it a special case or restatement, which the rubric scores NO. A note on the write-up: its "Why the hypothesis is needed" section presents this as a new large-cardinal phenomenon. It is just VP stated for the signature of groups.
- **NOVELTY.** The "same type" wording covers arbitrary signatures, including groups. Wikipedia's article states VP for structures of the same type and lists graph and category-theoretic equivalents. Adámek–Rosický, *Locally Presentable and Accessible Categories* (1994), Ch. 6, gives VP as "no rigid proper class" in the categories of structures they treat there. One search ("Vopěnka's principle … rigid proper class of groups … Adámek Rosický") turned up no source that states the groups version word for word. The result is still an immediate instance of the general VP statement in its standard form, so it is classified KNOWN.
- **Sources:**
  - [Vopěnka's principle (Wikipedia)](https://en.wikipedia.org/wiki/Vop%C4%9Bnka%27s_principle)
  - [Weak Vopěnka Principle for definable classes (arXiv 2012.11202)](https://www.arxiv.org/pdf/2012.11202)
  - [Accessible categories, set theory, and model theory (arXiv 1904.11307)](https://arxiv.org/pdf/1904.11307)
  - [JSL paper on WVP (Cambridge)](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/B95D82A33C8D715E042F24CE73CF2361/S0022481222000421a.pdf/the-weak-vopenka-principle-for-definable-classes-of-structures.pdf)

**Verdict:** not worth keeping. It is a renamed instance of VP restricted to groups.
