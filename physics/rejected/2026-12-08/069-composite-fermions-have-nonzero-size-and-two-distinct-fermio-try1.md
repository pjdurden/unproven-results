# Composite fermions have nonzero size, and two distinct fermions share a constituent

- Hypothesis: #69 Quarks and electrons are composite ([file](../../hypotheses/069-quarks-and-electrons-are-composite.md), [Lean](../../formal/H069.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [069-composite-fermions-have-nonzero-size-and-two-distinct-fermio-try1.lean](069-composite-fermions-have-nonzero-size-and-two-distinct-fermio-try1.lean)

## Result
Take a World where every quark and lepton has at least two constituents, and where the 12 quark and lepton species are built from fewer than 12 basic species. Two things then follow:
1. Every quark and lepton has a strictly positive radius, so none of them is pointlike.
2. Some two *different* quark/lepton species contain a common basic species. Different flavours, or different generations, therefore cannot be built from separate sets of matter. At least one preon is shared between them.

The second point is the main one. It uses nothing about charge or masses. It comes only from counting: there are fewer constituent species than fermion species.

## How it follows from the hypothesis
1. **Positive size.** A radius is never negative. If some fermion had radius 0, `pointlike_iff` would make it a single basic field with 1 constituent. The hypothesis says it has at least 2, so this is impossible. Every radius is therefore strictly positive.
2. **Pick a constituent.** Every fermion is made of something (`content_ne`). So we can choose one basic species `pick f` inside each fermion `f`.
3. **Suppose nothing is shared.** If no two distinct fermions had a constituent in common, then `pick` would be injective. Otherwise `pick f₁ = pick f₂` with `f₁ ≠ f₂` would be a shared constituent.
4. **Count.** The image of `pick` lies inside `constituentsUsed w`. Since `pick` is injective, that image has 12 = |Fermion| elements. So at least 12 basic species are used.
5. **Contradiction.** The hypothesis says fewer than 12 species are used. So some basic species must sit inside two different quark/lepton species.

## Why the hypothesis is needed
In the Standard-Model-like `elementaryWorld`, each quark and lepton is its own basic field `{finProdFinEquiv f}`. For two distinct fermions the constituents are `finProdFinEquiv f₁ ≠ finProdFinEquiv f₂`, because the equivalence is injective. So no constituent is shared and the Result fails. The radius part also fails there, since every radius is 0. Each part depends on one piece of the preon claim: "fewer species" forces the sharing, and "at least two constituents" forces positive size.

```lean
/-- Two distinct observed fermions contain a common basic species. -/
def SharesConstituent (w : World) : Prop :=
  ∃ f₁ f₂ : Fermion, f₁ ≠ f₂ ∧ ∃ b, b ∈ w.content f₁ ∧ b ∈ w.content f₂

/-- Every quark and lepton has nonzero spatial extent, and some two distinct quark/lepton
species share a basic constituent. -/
def Result (w : World) : Prop :=
  (∀ f : Fermion, 0 < w.radius f) ∧ SharesConstituent w
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English says what Result says: every fermion has positive radius, and two distinct fermions share a basic species. The phrase "different flavours, or different generations, therefore cannot be built from separate sets of matter" goes slightly further than Result. Result only says that *some* pair shares a constituent, not that every pair does, and not any particular flavour or generation pair. The rest of the text is accurate, so I count this as close enough.
- **From wild: no.** Neither part needs anything physical.
  - The radius part only combines the modelling assumption `pointlike_iff` with the hypothesis clause "card ≥ 2". The model defines radius 0 as "exactly one constituent", so this is a restatement, not a consequence.
  - The sharing part is the pigeonhole principle. Twelve fermions, each containing at least one species, drawn from fewer than 12 species, must share one. It uses only the "fewer species" clause, which is a counting assumption, not the physical content of compositeness. The "≥ 2 constituents" clause, the charge additivity, the masses and the generation structure play no part. The text itself admits the main point "comes only from counting".
  - Nothing here involves dynamics, binding or a compositeness scale. Even a non-composite world with fewer than 12 species and single-field content would share species (it would just break `card ≥ 2`). The physically wild part of the claim, that fermions have insides at some scale Λ, does no work.
- **Novelty: known.** Shared constituents are the defining aim of preon models. The rishon model (Harari–Shupe) builds all of one generation from T and V. Finite size of composite fermions is the textbook meaning of compositeness, tested through contact-interaction bounds on Λ. Pigeonhole is elementary mathematics. Search: "preon models fewer constituents than quarks and leptons shared constituents finite size compositeness scale".
- **Verdict.** Not worth keeping. It is a definitional unpacking plus pigeonhole.

Sources:
- [Composite or Pre-Quark Models (Ole Miss)](https://www.phy.olemiss.edu/~luca/Topics/part/composite.html)
- [The flavour of SU(15) composite quarks and leptons (arXiv:2608.00166)](https://arxiv.org/pdf/2608.00166)
- [A model of quark and lepton compositeness (arXiv:2112.15132)](https://arxiv.org/pdf/2112.15132)
- [Composite Leptons and Quarks from Hexad Preons (arXiv:1112.0181)](https://arxiv.org/pdf/1112.0181)
- [hep-ph/9611343](https://ar5iv.labs.arxiv.org/html/hep-ph/9611343)
- [Preon (Wikipedia)](https://en.wikipedia.org/wiki/Preon)
