# Under the preon hypothesis, two different extended fermions must share a constituent

- Hypothesis: #69 Quarks and electrons are composite ([file](../../hypotheses/069-quarks-and-electrons-are-composite.md), [Lean](../../formal/H069.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [069-under-the-preon-hypothesis-two-different-extended-fermions-m-try1.lean](069-under-the-preon-hypothesis-two-different-extended-fermions-m-try1.lean)

## Result
In any World that satisfies the hypothesis, there are two different observed fermions f ≠ g with these properties:
- both have strictly positive radius, so neither is pointlike;
- one basic species occurs inside both of them.

Physically, a quark or lepton cannot be built from its own private constituents. At least two distinct quark/lepton states must contain the same basic field. This shared content is what produces contact interactions between different species of the kind that collider bounds such as the dimuon contact scale constrain.

## How it follows from the hypothesis
1. Each fermion f has nonempty content, so we can pick a basic species `pick f` that occurs in `content f`.
2. This picked species lies in `constituentsUsed w`, because that set is the union of all the contents. So `pick` maps the 12 observed fermions into the set of used species.
3. The hypothesis says fewer than 12 species are used. By the pigeonhole principle (`Fintype.exists_ne_map_eq_of_card_lt`), there are distinct f ≠ g with `pick f = pick g`. That one species then occurs in both contents.
4. The hypothesis also says every fermion has at least 2 constituents. So its constituent count is not 1. By `pointlike_iff`, its radius is not 0. Since the radius is nonnegative, it is strictly positive. Applying this to both f and g gives the result.

## Why the hypothesis is needed
In `elementaryWorld`, every quark and lepton is its own basic field with radius 0. In that world no fermion has positive radius, and no two fermions share a constituent, so Result fails. Each half of the hypothesis drives one part of the proof:
- the "fewer species" clause gives the shared constituent through pigeonhole;
- the "at least two constituents" clause gives the positive radii.

```lean
/-- Two distinct observed fermions, both spatially extended, contain a common basic species. -/
def Result (w : World) : Prop :=
  ∃ f g : Fermion, f ≠ g ∧ 0 < w.radius f ∧ 0 < w.radius g ∧
    ∃ b : Fin w.nBasic, b ∈ w.content f ∧ b ∈ w.content g
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The bullet-point claim says exactly what `Result` says: there are two fermions f ≠ g, both have radius > 0, and some basic species b is in both of their contents. The physics commentary goes further than the theorem, though. It says shared content "is what produces contact interactions … that collider bounds constrain", and `Result` contains nothing about interactions, contact operators, scales or the dimuon bound. That sentence is decoration, not part of the result. The formal statement itself matches, so I'm not marking MATCH as NO, but this paragraph should be cut.
- **Not from the wild part.** The result is pigeonhole plus a definition you can unfold.
  - **Shared constituent.** The hypothesis says fewer than 12 basic species are used across 12 fermions, and each fermion contains at least one species. By pigeonhole, two fermions contain the same species. This is the "fewer species" clause restated as a fact about a function's image. Any finite assignment with a smaller image does the same thing, whether or not anything is composite. The physical content of compositeness (binding, new interactions, a scale Λ, excited states) is never used.
  - **Positive radius.** This comes from the modelling assumption `pointlike_iff`, which says radius is 0 exactly when the content has one element, combined with `card ≥ 2`. That is a definition chosen to make "composite" and "extended" the same thing. Nothing new comes out of it.
  - So the theorem says "a function from 12 elements into fewer than 12 has a collision", with a label attached. It's a restatement of the hypothesis. It's also weaker than what every real preon model already has: in the rishon witness, every pair of fermions from different generations has identical content.
- **Physics.** "Two fermions share a preon species" is not the condition for contact interactions. Compositeness at scale Λ gives four-fermion contact terms between constituents' bound states whether or not species are shared. For example, the qqℓℓ operators that the dimuon bounds limit come from common binding dynamics, not from pigeonhole. So even the motivating physical reading doesn't hold up.
- **Novelty.** The whole point of preon models is to use fewer basic particles than the Standard Model, so shared constituents follow by construction. Shared constituents are also the textbook reason preon models are expected to allow proton decay (p→e⁺X, "made of the same kind of stuff"). Search used: "preon models fewer preons than quarks and leptons shared constituents rishon economy". The rishon model builds all quarks and leptons from 2 preons and their antiparticles.
- **Verdict.** I wouldn't keep this. It's a pigeonhole tautology on top of definitions that were built to produce it.

Sources:
- [Preon – Wikipedia](https://en.wikipedia.org/wiki/Preon)
- [Rishon model – Wikipedia](https://EN.wikipedia.com/wiki/Rishon_model)
- [Preon Trinity (hep-ph/9802339)](https://arxiv.org/pdf/hep-ph/9802339)
- [hep-ph/9909569](https://arxiv.org/pdf/hep-ph/9909569)
