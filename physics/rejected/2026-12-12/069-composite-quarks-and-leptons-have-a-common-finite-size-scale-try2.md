# Composite quarks and leptons have a common finite size scale and share constituents

- Hypothesis: #69 Quarks and electrons are composite ([file](../../hypotheses/069-quarks-and-electrons-are-composite.md), [Lean](../../formal/H069.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [069-composite-quarks-and-leptons-have-a-common-finite-size-scale-try2.lean](069-composite-quarks-and-leptons-have-a-common-finite-size-scale-try2.lean)

## Result
In any world where the preon hypothesis holds, both of the following are true:

1. **Common size floor.** There is a single positive length r with radius(f) ≥ r for all twelve quarks and leptons. So one finite compositeness scale Λ ~ 1/r covers the whole spectrum. No quark or lepton can be pointlike, and none can come arbitrarily close to being pointlike.
2. **Shared constituent.** Two different quarks or leptons contain the same basic species. When two fermions share a constituent, exchanging that constituent produces a four-fermion contact interaction at the scale Λ. That is the kind of effect the LHC dimuon searches look for.

## How it follows from the hypothesis
1. Fix a fermion f. The hypothesis gives f at least 2 constituents, so f is not made of exactly 1.
2. In the model, radius(f) = 0 exactly when f has 1 constituent. So radius(f) ≠ 0. Since radius(f) ≥ 0, this gives radius(f) > 0.
3. There are only 12 fermions, so some f₀ has the smallest radius. Take r = radius(f₀). Then r > 0 and r ≤ radius(f) for every f.
4. For the second part, suppose no two distinct fermions share a constituent. Every fermion has some constituent, so pick one, sel(f), for each f.
5. If sel(f) = sel(g) with f ≠ g, then f and g share that species, which contradicts step 4. So sel is injective.
6. Every sel(f) is one of the species actually used. An injective map from the 12 fermions into the used species means at least 12 species are used.
7. The hypothesis says fewer than 12 species are used. This contradiction means some pair of distinct fermions shares a constituent.

## Why the hypothesis is needed
In the Standard-Model-like world `elementaryWorld`, every fermion is its own basic field and has radius 0. So no positive r can sit below all the radii, and the Result fails there. The two halves of the hypothesis do separate jobs:
- "At least 2 constituents" gives the size floor. It works through the pointlike-iff-elementary link.
- "Fewer basic species than fermions" gives the shared constituent.

```lean
/-- Composite consequences: (1) one positive length bounds every quark/lepton radius from
below (a finite common compositeness scale), and (2) two distinct quarks/leptons share a
basic constituent (the source of four-fermion contact interactions). -/
def Result (w : World) : Prop :=
  (∃ r : ℝ, 0 < r ∧ ∀ f : Fermion, r ≤ w.radius f) ∧
  (∃ f g : Fermion, f ≠ g ∧ ∃ b : Fin w.nBasic, b ∈ w.content f ∧ b ∈ w.content g)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**MATCH.** The first claim in the English matches `Result`. "One positive r with r ≤ radius(f) for all twelve f" is what the Lean says, and "none can be pointlike or arbitrarily close" follows from it. The second claim adds physics that the Lean doesn't contain. `Result` only says that two different fermions have a basic species in common, a plain fact about the multisets. The English goes on to say that "exchanging that constituent produces a four-fermion contact interaction at the scale Λ… the kind of effect the LHC dimuon searches look for." Nothing in `World` models interactions or dynamics, and nothing ties Λ to the shared constituent. The title "share constituents" is fine, but the English uses the contact-interaction claim to make the result sound physically meaningful, and that claim goes beyond `Result`. Another, smaller overclaim: "one finite compositeness scale covers the whole spectrum" makes a minimum over 12 numbers sound like a single physical scale.

**FROM_WILD.** Both parts follow from the modelling assumptions plus elementary math. Neither depends on the physics of compositeness.
- Part 1: the assumption `pointlike_iff` (radius = 0 ↔ card = 1) puts "composite ⇒ has size" into the model by definition. Add "card ≥ 2", and radius > 0 is immediate. A finite set of positive reals has a positive minimum, so the common floor is just that. The "common scale" is an artifact of having 12 fermions, not a physical result.
- Part 2: this is the pigeonhole principle. Fewer than 12 species are used and every fermion contains at least one, so two fermions must share a species. You get the same conclusion from any assignment of nonempty sets to 12 objects drawn from fewer than 12 labels. Physics plays no part.

The hypothesis is used only to supply the premises "card ≥ 2" and "fewer species", and the conclusions are those premises restated through the definitions plus pigeonhole. The counterexample `elementaryWorld` breaks those premises, but it isn't evidence that the result depends on compositeness physics.

**NOVELTY.** The physics content is textbook. Eichten, Lane and Peskin (PRL 50, 811, 1983) argued that composite quarks and leptons must produce flavor-diagonal contact interactions suppressed by a compositeness scale Λ. That framework is exactly the one the LHC dimuon contact-interaction searches cite. "Composite particles have finite size ~1/Λ" is the basic definition of compositeness. The formal content (a positive minimum over a finite set, plus pigeonhole) is trivial mathematics.

Searches: "Eichten Lane Peskin 1983 new tests for quark and lepton substructure contact interactions compositeness scale".

**Verdict:** don't keep it. The result is the modelling assumptions restated plus pigeonhole, and the English adds a contact-interaction claim the Lean never states.

Sources:
- [SLAC-PUB-3128 (Eichten, Lane, Peskin)](https://www.slac.stanford.edu/pubs/slacpubs/3000/slac-pub-3128.pdf)
- [OSTI: New Tests for Quark and Lepton Substructure](https://www.osti.gov/biblio/1446807)
- [Eichten & Keller, hep-ph/9801258 (later use of the ELP contact interaction)](https://arxiv.org/pdf/hep-ph/9801258)
