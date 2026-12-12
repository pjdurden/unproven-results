# In a preon world, two different quarks or leptons share a basic constituent, and both have nonzero size

- Hypothesis: #69 Quarks and electrons are composite ([file](../../hypotheses/069-quarks-and-electrons-are-composite.md), [Lean](../../formal/H069.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [069-in-a-preon-world-two-different-quarks-or-leptons-share-a-bas-try3.lean](069-in-a-preon-world-two-different-quarks-or-leptons-share-a-bas-try3.lean)

## Result
Assume every quark and lepton is a bound state of at least two constituents, and that all of them are built from fewer basic species than the 12 quark and lepton species. Then two different fermions f ≠ g contain the same basic species b, and both f and g have strictly positive spatial radius.

In physical terms, the 12 observed fermions cannot each have their own private set of constituents. At least two distinct, spatially extended fermions share a common ingredient. That shared constituent is what gives the two of them a common contact interaction at the compositeness scale, which is the kind of effect the dimuon contact-interaction searches look for. The Standard Model picture fails this statement on both counts: no fermion shares a field with another, and every fermion is pointlike.

## How it follows from the hypothesis
1. Every fermion has nonempty content (`content_ne`), so each fermion f has at least one constituent. Pick one and call it `pick f`.
2. Each `pick f` is one of the species actually used, so `pick f ∈ constituentsUsed w`.
3. Suppose no two distinct fermions share a species. Then the map f ↦ `pick f` from the 12 fermions into the used species is injective: if two fermions had the same picked species, they would share it.
4. An injective map gives 12 ≤ (number of used species). The "fewer basic species" clause says that number is below 12, so we have a contradiction. Hence some f ≠ g share a species b.
5. Every fermion has at least 2 constituents, so its constituent count is not 1. By `pointlike_iff` its radius is not 0, and since the radius is nonnegative, it is positive. This applies to both f and g.

## Why the hypothesis is needed
In `elementaryWorld` every fermion is its own single basic field, and every fermion has radius 0. So no fermion has positive radius, and distinct fermions never share a constituent. The sharing part (steps 3 and 4) uses the "fewer species" clause that the rejected result never touched. The size part uses the "bound state" clause through `pointlike_iff`.

```lean
/-- Two different quarks/leptons share a basic constituent species, and both are
spatially extended (nonzero radius). -/
def Result (w : World) : Prop :=
  ∃ f g : Fermion, f ≠ g ∧ (∃ b, b ∈ w.content f ∧ b ∈ w.content g) ∧
    0 < w.radius f ∧ 0 < w.radius g
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: Verdict: not worth keeping.

**MATCH.** The English claim says the same thing as `Result`: there are two distinct fermions f ≠ g, they share a basic species b, and both have radius > 0. The sentence about a "common contact interaction" is interpretation that `Result` does not encode, but it is presented as commentary rather than as part of the claim. So this is a match, though a slightly generous one.

**FROM_WILD.** `Result` does not depend on the wild part of the hypothesis. Each half is either counting or a renaming of something the model already assumes.
- **Sharing half.** This is the pigeonhole principle. Each of the 12 fermions has at least one constituent (`content_ne`, a modelling assumption), and the hypothesis says fewer than 12 species are used, so two fermions must share one. That is a fact about finite sets. It uses none of the physics of binding, preon dynamics, or generations as excitations.
- **Radius half.** This is the bound-state clause, 2 ≤ card, rewritten through the modelling axiom `pointlike_iff`. That axiom defines radius = 0 to mean "exactly one constituent", so "positive radius" here just means "composite". It is a restatement, not a consequence.
- **The contrast with `elementaryWorld`.** This only shows that the hypothesis is used at all. It does not show that it is used in a non-trivial way.
- **Overall.** The result is a pigeonhole argument plus an unwrapped definition. Neither side predicts anything physical such as a scale, a cross-section, or a mass relation. Even the "contact interaction" reading is not formalised.

**NOVELTY.** That quarks and leptons share constituents is the starting point of every preon model, not a derived result. In the Harari–Shupe rishon model, two rishon types plus their antiparticles build all the quarks and leptons, and the Lean witness in the hypothesis is that same model. Contact-interaction searches already assume shared constituents. The pigeonhole fact is elementary combinatorics.

Searches: one standard web search, "preon models quarks leptons share common constituents rishon model contact interactions compositeness scale". Sources:
- [arXiv physics/0702113](https://arxiv.org/pdf/physics/0702113): rishons build all quarks and leptons from 2 types plus antiparticles
- [Harari, Nucl. Phys. B 204](https://www.weizmann.ac.il/particle/harari/sites/particle.harari/files/uploads/nuclear_physicsb_vol204.pdf)
- [arXiv 1112.0181](https://arxiv.org/pdf/1112.0181): Harari–Shupe model, other generations as excitations
- [Ole Miss composite-models page](https://www.phy.olemiss.edu/~luca/Topics/part/composite.html): Λ > 1 TeV from contact interactions
- [arXiv 2211.02211](https://arxiv.org/pdf/2211.02211): shared constituents and proton decay
- [arXiv hep-ph/9904493](https://arxiv.org/pdf/hep-ph/9904493)
- [Physics Forums thread](https://www.physicsforums.com/threads/why-are-preon-models-in-particle-physics-often-overlooked.1006316/post-6539669)
