# Preons force every quark and lepton to have finite size and some pair to share a constituent

- Hypothesis: #69 Quarks and electrons are composite ([file](../../hypotheses/069-quarks-and-electrons-are-composite.md), [Lean](../../formal/H069.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [069-preons-force-every-quark-and-lepton-to-have-finite-size-and-try1.lean](069-preons-force-every-quark-and-lepton-to-have-finite-size-and-try1.lean)

## Result
In any world that satisfies the assumptions, suppose the preon hypothesis holds. Then two things follow:
1. Every one of the 12 quarks and leptons has strictly positive spatial radius, so the compositeness scale 1/radius is finite for every one of them.
2. Two different quarks or leptons share a basic constituent species. This shared species is what would link different fermion species through contact interactions.

## How it follows from the hypothesis
1. Fix a fermion f. The hypothesis says f has at least 2 constituents. If its radius were 0, the `pointlike_iff` assumption would make it have exactly 1 constituent, which is a contradiction. Radii are never negative, so the radius is strictly positive.
2. Suppose, for contradiction, that no basic species appears in two different fermions.
3. Each fermion's content is nonempty, so we can pick one constituent `b f` for each fermion f.
4. Each `b f` lies in the set of species used, so `f ↦ b f` is a map from the 12 fermions into that set.
5. By step 2 this map is injective: if `b f₁ = b f₂` with `f₁ ≠ f₂`, those two fermions would share a species.
6. An injective map gives 12 ≤ (number of species used). The hypothesis says that number is below 12, so step 2 is false and some pair shares a constituent.

## Why the hypothesis is needed
Take the Standard-Model-like world, where every quark and lepton is its own pointlike basic field. It satisfies all the assumptions, but every radius is 0, so the Result fails there (`needs`). The assumptions alone do not force finite size or shared constituents. Only the preon claim does: at least two constituents per fermion, and fewer species than fermions.

```lean
/-- Two distinct observed fermions contain a common basic species. -/
def SharesConstituent (w : World) : Prop :=
  ∃ f g : Fermion, f ≠ g ∧ ∃ b, b ∈ w.content f ∧ b ∈ w.content g

/-- Every quark and lepton has positive size, and some two of them share a constituent. -/
def Result (w : World) : Prop :=
  (∀ f : Fermion, 0 < w.radius f) ∧ SharesConstituent w
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: The English mostly matches the Result. It adds two glosses that the Lean statement doesn't contain: "compositeness scale 1/radius is finite" and "this shared species is what would link fermions through contact interactions". Both are commentary rather than extra claims, so I count it as a match.

FROM_WILD is a firm NO. Both halves of the Result come straight from the definitions, not from the physics of preons.
1. **Positive radius.** The modelling assumption `pointlike_iff` says radius = 0 exactly when a fermion has one constituent. The hypothesis says every fermion has at least two. So "radius > 0" is just "composite" restated through the World's own definition of size. No real physics is used.
2. **Shared constituent.** This is the pigeonhole principle applied to the hypothesis's second half: 12 fermions, each with a nonempty content, built from fewer than 12 species, must reuse a species. It doesn't even need the "≥ 2 constituents" part. Any world with fewer species than fermions gives the same result, so this is the counting clause of the hypothesis rewritten. The physical idea in "fewer, more basic particles" is chosen in the hypothesis itself, so nothing new comes out of it.

The `needs` example only shows the hypothesis is non-vacuous. It doesn't make the consequence substantive.

NOVELTY: This is textbook material. Finite size or form factors, and contact interactions between fermions that share constituents, are the standard definition of what compositeness predicts (Eichten–Lane–Peskin 1983 and later contact-interaction searches). The counting step is plain pigeonhole. Search: "preon models fewer constituents than quarks leptons shared constituents contact interactions compositeness scale finite size". Representative hits: [hep-ph/9509390](https://arxiv.org/pdf/hep-ph/9509390) and [LPC 95-41](https://ar5iv.labs.arxiv.org/html/hep-ph/9509390), which note that shared constituents imply non-diagonal contact interactions; [hep-ph/9610382](https://arxiv.org/pdf/hep-ph/9610382) on contact interactions as the main compositeness test; [SLAC-PUB-9632](https://www.slac.stanford.edu/pubs/slacpubs/9500/slac-pub-9632.pdf); [1707.08897](https://arxiv.org/pdf/1707.08897).

Verdict: not worth keeping. The Result is the hypothesis's definitions plus pigeonhole.
