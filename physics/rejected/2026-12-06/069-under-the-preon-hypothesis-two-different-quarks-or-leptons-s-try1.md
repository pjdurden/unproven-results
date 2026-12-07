# Under the preon hypothesis, two different quarks or leptons share a basic constituent

- Hypothesis: #69 Quarks and electrons are composite ([file](../../hypotheses/069-quarks-and-electrons-are-composite.md), [Lean](../../formal/H069.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [069-under-the-preon-hypothesis-two-different-quarks-or-leptons-s-try1.lean](069-under-the-preon-hypothesis-two-different-quarks-or-leptons-s-try1.lean)

## Result
In any world that satisfies the preon hypothesis, there are two different observed fermions f ≠ g (quarks or leptons, from any generations) and one basic species b that appears in the constituent content of both. Put simply, the composite quarks and leptons cannot each be built from their own private set of building blocks. At least one preon is common to two different particles. This is what would let a preon theory link different quarks and leptons through rearrangements of their constituents.

## How it follows from the hypothesis
1. Every fermion's content is a nonempty multiset (`content_ne`). So for each fermion f we can choose a constituent `p f ∈ content f`.
2. Each chosen constituent `p f` lies in `constituentsUsed w`, the union over all fermions of their constituent species (`Finset.mem_biUnion`, `Multiset.mem_toFinset`).
3. The hypothesis says `constituentsUsed w` has fewer elements than the 12 quark and lepton species, which is the size of `Finset.univ` on `Fermion`.
4. By the pigeonhole principle (`Finset.exists_ne_map_eq_of_card_lt_of_maps_to`), the map `p` from 12 fermions into fewer than 12 species is not injective. So there are f ≠ g with `p f = p g`.
5. Then b := p f lies in the content of f, and also in the content of g, because `p f = p g ∈ content g`.

## Why the hypothesis is needed
In the Standard-Model-like `elementaryWorld`, each fermion is the single basic field `finProdFinEquiv f`. If b were in the content of both f and g, then `b = finProdFinEquiv f` and `b = finProdFinEquiv g`. Since the equivalence is injective, that gives f = g. So no two distinct fermions share a constituent there, and Result fails. The step that forces sharing is the claim of "fewer, more basic particles".

```lean
/-- Two distinct observed quarks/leptons contain a common basic constituent. -/
def Result (w : World) : Prop :=
  ∃ f g : Fermion, f ≠ g ∧ ∃ b : Fin w.nBasic, b ∈ w.content f ∧ b ∈ w.content g
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim says the same thing as `Result`: there are f ≠ g and one basic species b that appears in the content of both. The sentence about linking particles through "rearrangements" is commentary, not part of the claim. It does not overstate anything.
- **From the wild part.** No. The wild part of the hypothesis is compositeness: quarks and leptons have insides. The proof never uses that clause (`∀ f, 2 ≤ card (content f)`). It uses only the cardinality clause (fewer than 12 species used), the modelling assumption `content_ne`, and the pigeonhole principle. That is 12 nonempty sets drawn from fewer than 12 labels, so two of them must share a label. This is a finite-combinatorics fact.
- **The result holds without compositeness.** Take a fully elementary, pointlike world with 11 species in which, say, the e and μ map to the same single field. It satisfies `Result` with no compositeness at all. So the result follows from one counting clause of the hypothesis plus known mathematics, and the counting clause is only an encoding of "fewer". It is a restatement of "fewer basic species than fermions", not a consequence of quarks and leptons having insides. Wanting "two particles share a constituent" was the whole point of building a preon model (economy), so the result is a definitional corollary, not an insight.
- **Weak test.** Showing that `elementaryWorld` breaks `Result` only shows that the cardinality clause is needed. It does not involve the compositeness claim.
- **Novelty.** Preon models are designed so that a small set of constituents is shared across quarks and leptons. For example, in the Harari–Shupe rishon model every fermion is made of three rishons drawn from T, V and their antiparticles. Sharing is built into the models and is textbook-level. Search: "preon models fewer constituents than quarks and leptons shared constituents rishon economy".
- **Verdict.** Not worth keeping.

Sources:
- [Preon (Wikipedia)](https://en.wikipedia.org/wiki/Preon)
- [Rishon model (Wikipedia)](https://EN.wikipedia.com/wiki/Rishon_model)
- [The Harari-Shupe preon model and nonrelativistic quantum phase space (arXiv:0803.0223)](https://arxiv.org/pdf/0803.0223)
- [arXiv hep-ph/9709227](https://arxiv.org/pdf/hep-ph/9709227v1)
