# Composite quarks and leptons all have nonzero size, and at least two of them share a basic constituent

- Hypothesis: #69 Quarks and electrons are composite ([file](../../hypotheses/069-quarks-and-electrons-are-composite.md), [Lean](../../formal/H069.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [069-composite-quarks-and-leptons-all-have-nonzero-size-and-at-le-try1.lean](069-composite-quarks-and-leptons-all-have-nonzero-size-and-at-le-try1.lean)

## Result
In any World where every quark and lepton is built from at least two constituents, and the number of basic species used is smaller than the number of quark and lepton species, two things hold:
1. **No observed fermion is pointlike.** Every one of the 12 quarks and leptons has strictly positive radius, so each has a finite compositeness scale.
2. **Two different observed fermions share a constituent.** There are two distinct quarks or leptons with a common basic species among their constituents. The observed fermions cannot be independent bound states made from separate sets of building blocks.

## How it follows from the hypothesis
1. Take any fermion f. Its radius is nonnegative, so either it is positive or it equals 0. If it were 0, then `pointlike_iff` would say that f has exactly one constituent. That contradicts the bound-state part of the hypothesis (at least 2 constituents). So the radius is positive.
2. For the second claim, suppose the opposite: no basic species appears in two different fermions.
3. Every fermion has a nonempty content (`content_ne`). So for each fermion f we can choose a constituent p(f), and p(f) lies in `constituentsUsed`.
4. Because no species is shared, p is injective. If p(f) = p(g), that species is a constituent of both f and g, which forces f = g.
5. An injective map from the 12 fermions into `constituentsUsed` gives 12 ≤ |constituentsUsed|. This contradicts the "fewer species" part of the hypothesis, |constituentsUsed| < 12. So some species is shared.

## Why the hypothesis is needed
The Standard-Model-like `elementaryWorld` satisfies every modelling assumption, but the Result fails there. Each fermion is its own single basic field, so its radius is 0 (and no two fermions share a constituent either). The positivity in step 1 depends on the bound-state part of the hypothesis. The forced sharing in steps 2 to 5 depends on the "fewer basic species" part.

```lean
/-- Every quark and lepton has nonzero spatial size, and some basic field is a
constituent of two distinct observed quarks/leptons. -/
def Result (w : World) : Prop :=
  (∀ f : Fermion, 0 < w.radius f) ∧
  ∃ f g : Fermion, f ≠ g ∧ ∃ b, b ∈ w.content f ∧ b ∈ w.content g
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: The two halves of Result are trivial consequences of how the hypothesis and the modelling assumptions are defined. This is not physics that the wild claim produces.

**Match.** The English matches Result. Every one of the 12 fermions has radius > 0, and there exist f ≠ g that share a basic species b. The added gloss, "finite compositeness scale" and "not independent bound states from separate building blocks," is a light reading of the same statement and claims nothing more.

**Not from the wild part.**
- **Part 1 (radius > 0).** The `World` structure assumes `pointlike_iff`: radius is 0 exactly when the fermion has one constituent. The hypothesis says every fermion has at least 2 constituents. Together these give radius ≠ 0, and `radius_nonneg` makes it positive. This is just "composite ⇒ not elementary" restated through a definition the modeller chose. "Size" carries no physical content beyond that biconditional. Nothing about compositeness dynamics, form factors or contact interactions is used. The radius is a dummy variable tied to constituent count by fiat.
- **Part 2 (shared constituent).** The hypothesis says fewer than 12 species are used. Each fermion has a nonempty content. The pigeonhole principle then forces two fermions to share a species. This is a direct rewording of the "fewer species" clause. In fact "fewer constituent species than composites, so some species is reused" is almost what the word "preon" means. The hypothesis supplies only the inequality |used| < 12. The rest is elementary combinatorics.
- **Not used.** No physical input appears: no charges, masses, generations or experimental bounds. `charge_add` and the masses are irrelevant to the proof.
- **Verdict.** This is a restatement or immediate consequence of the definition of `Hypothesis` plus `pointlike_iff`. FROM_WILD = NO.

**Novelty.** Both statements are part of the standard preon setup. The whole point of preon models (rishon, haplon and others) is a small set of preons, two to four species, shared across all quarks and leptons. Finite size, set by the compositeness scale Λ, is the standard way compositeness is understood and tested (Λ > a few TeV). Nothing here is new. I ran one standard web search on preon models with fewer, shared constituents and the compositeness scale.

Sources:
- [Preon (Wikipedia)](https://en.wikipedia.org/wiki/Preon)
- [Composite or Pre-Quark Models (Ole Miss)](https://www.phy.olemiss.edu/~luca/Topics/part/composite.html)
- [arXiv hep-ph/9709227](https://arxiv.org/pdf/hep-ph/9709227v1)
- [arXiv hep-ph/9909569](https://arxiv.org/pdf/hep-ph/9909569)
- [ar5iv hep-ph/9802339](https://ar5iv.labs.arxiv.org/html/hep-ph/9802339)
- [Composite Leptons and Quarks from Hexad Preons, arXiv 1112.0181](https://arxiv.org/pdf/1112.0181)
- [arXiv hep-ex/0007043](https://arxiv.org/pdf/hep-ex/0007043)
- [Durham thesis 7906](https://etheses.durham.ac.uk/id/eprint/7906/1/7906_4903.PDF)
