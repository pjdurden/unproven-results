# Preons force some basic field to sit inside two different quarks or leptons, and no quark or lepton can be pointlike

- Hypothesis: #69 Quarks and electrons are composite ([file](../../hypotheses/069-quarks-and-electrons-are-composite.md), [Lean](../../formal/H069.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [069-preons-force-some-basic-field-to-sit-inside-two-different-qu-try1.lean](069-preons-force-some-basic-field-to-sit-inside-two-different-qu-try1.lean)

## Result
Assume every quark and lepton is a bound state of at least two constituents. Assume also that all of them together use fewer basic species than there are quark and lepton species (12). Two things then follow:

1. **Shared constituent.** Two *different* observed fermions contain the same basic field. That shared field might sit inside both an electron and a quark, or inside the generation-1 and generation-2 up quarks.
2. **No pointlike fermion.** Every quark and lepton has a spatial size greater than zero. That size stands for 1/Λ, where Λ is the compositeness scale, so all twelve fermions must have a finite compositeness scale.

The shared constituent is the main point. "Fewer species" is only a count, but it forces a link between particles that look unrelated: the fermions cannot each have their own private building blocks.

## How it follows from the hypothesis
1. Every fermion's content is a nonzero multiset (`content_ne`). So for each fermion f we can choose one of its constituents, `pick f`.
2. Suppose, for contradiction, that no two distinct fermions share a constituent. If `pick a = pick b`, that basic field lies in the content of both a and b, which forces a = b. So `pick` is injective on all 12 fermions.
3. Each `pick f` belongs to `constituentsUsed`. An injection from the 12 fermions into that set gives `12 ≤ card constituentsUsed`.
4. This contradicts `card constituentsUsed < 12`. So some basic field is shared by two distinct fermions.
5. For the size: `radius f ≥ 0` always holds. If `radius f = 0`, then `pointlike_iff` says f has exactly one constituent, but the hypothesis says it has at least two. So `radius f > 0`.

## Why the hypothesis is needed
Take the Standard-Model-like world `elementaryWorld`, where each of the 12 fermions is its own basic field. Each fermion's content is a different single field, so no basic field sits inside two different fermions, and the Result fails. Every structural assumption in `World` still holds there: additive charge, nonempty content, and size zero exactly when elementary. The only thing that rules this world out is the preon claim that there are fewer basic species than fermions.

```lean
/-- Some basic field is a constituent of two different observed fermions. -/
def SharedConstituent (w : World) : Prop :=
  ∃ f g : Fermion, f ≠ g ∧ ∃ b, b ∈ w.content f ∧ b ∈ w.content g

/-- Two distinct quarks/leptons share a basic constituent, and every quark and lepton
has strictly positive spatial extent (finite compositeness scale). -/
def Result (w : World) : Prop :=
  SharedConstituent w ∧ ∀ f : Fermion, 0 < w.radius f
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English says two distinct fermions share a basic constituent, and every fermion has radius > 0. That is exactly `SharedConstituent w ∧ ∀ f, 0 < w.radius f`. The extra phrases ("might sit inside both an electron and a quark", "finite compositeness scale") are illustrations or a reading of `radius`, not added claims. One mild overstatement is "forces a link between particles that look unrelated". The Result allows the shared field to sit only inside two generations of the same type, such as u₁ and u₂. Those don't look unrelated, but the English does list that case, so I accept the match.
- **From_wild: no.** Both conjuncts fall out trivially.
  - The shared constituent is just the pigeonhole principle. The hypothesis says 12 fermions are built from fewer than 12 species, and each fermion has a nonempty content, so two fermions must share a species. The "fewer species" clause is basically the negation of "each fermion has its own private constituent", so this part restates the hypothesis.
  - Positive radius comes from the modelling axiom `pointlike_iff` (radius = 0 ↔ exactly one constituent) together with the first clause (≥ 2 constituents). The physics was put in by hand when `radius` was defined as "zero exactly when there is a single constituent". Nothing about compositeness scales is derived; the axiom just relabels "composite" as "radius > 0".
  - Nothing here uses the charges, the masses, the generation structure, or the 7 TeV bound. The theorem is pigeonhole plus a definitional unfolding.
- **Novelty: known.** Shared constituents are the defining feature of preon models: rishon/Harari–Shupe builds all fermions from 2 preons plus their antiparticles. Finite size ~1/Λ is the standard meaning of compositeness, which is what the contact-interaction searches test. The literature also notes the consequence that "quarks and leptons are made of the same kind of stuff", which is why it worries about proton decay. The search "preon models fewer constituents shared among quarks and leptons rishon compositeness scale finite size" found:
  - [arXiv hep-ph/9904493](https://arxiv.org/pdf/hep-ph/9904493)
  - [Ole Miss composite/pre-quark models page](https://www.phy.olemiss.edu/~luca/Topics/part/composite.html)
  - [PhysicsForums preon discussion](https://www.physicsforums.com/threads/why-are-preon-models-in-particle-physics-often-overlooked.1006316/post-6539669)
  - [arXiv 1112.0181 (hexad preons)](https://arxiv.org/pdf/1112.0181)
  - [arXiv hep-ph/0503213](https://arxiv.org/pdf/hep-ph/0503213)
  - [Durham thesis 7906](https://etheses.durham.ac.uk/id/eprint/7906/1/7906_4903.PDF)
- **Verdict:** not worth keeping. It is a pigeonhole tautology plus an axiom unfolding.
