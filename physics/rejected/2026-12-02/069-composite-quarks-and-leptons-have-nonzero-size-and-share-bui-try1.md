# Composite quarks and leptons have nonzero size and share building blocks

- Hypothesis: #69 Quarks and electrons are composite ([file](../../hypotheses/069-quarks-and-electrons-are-composite.md), [Lean](../../formal/H069.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [069-composite-quarks-and-leptons-have-nonzero-size-and-share-bui-try1.lean](069-composite-quarks-and-leptons-have-nonzero-size-and-share-bui-try1.lean)

## Result
In every World where the preon hypothesis holds, two things are true:
1. Every quark and lepton has a strictly positive radius, so none of them is pointlike.
2. At least two different observed fermions share a basic constituent species: some basic field occurs inside both of them.

The second part is the more important one. There are fewer basic species than quark and lepton species, so each observed fermion cannot be built from its own private set of constituents. At least two of them must contain a common ingredient. In preon models, links such as quark-lepton or cross-generation transitions come from shared constituents like this.

## How it follows from the hypothesis
1. Fix a fermion `f`. The hypothesis says it has at least 2 constituents. If its radius were 0, `pointlike_iff` would force its content to have exactly 1 element, which contradicts the hypothesis. The radius is nonnegative and not zero, so it is positive.
2. Every fermion's content is nonempty (`content_ne`). So we can choose one constituent `φ f ∈ content f` for each of the 12 fermions.
3. Suppose no two distinct fermions share a constituent. Then `φ` is injective: if `φ f = φ g`, that species lies in the content of both `f` and `g`, so `f = g`.
4. The image of `φ` lies inside `constituentsUsed w`. So `12 = card(image φ) ≤ card(constituentsUsed w)`.
5. The hypothesis says `card(constituentsUsed w) < 12`. This contradicts step 4, so some pair of distinct fermions shares a constituent.

## Why the hypothesis is needed
The Standard-Model-like `elementaryWorld` satisfies every modelling assumption. In it, each fermion is its own single basic field, given by the bijection `finProdFinEquiv`. No two distinct fermions share a constituent, and every radius is 0, so the Result fails there. The argument uses both parts of the hypothesis: compositeness gives the positive size, and having fewer species than fermions drives the pigeonhole step.

```lean
/-- Two distinct observed fermions contain a common basic constituent species. -/
def SharedConstituent (w : World) : Prop :=
  ∃ f g : Fermion, f ≠ g ∧ ∃ b : Fin w.nBasic, b ∈ w.content f ∧ b ∈ w.content g

/-- Every quark and lepton has nonzero size, and some two of them share a building block. -/
def Result (w : World) : Prop :=
  (∀ f : Fermion, 0 < w.radius f) ∧ SharedConstituent w
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The two numbered claims are exactly the two parts of `Result`: every radius is positive (`∀ f, 0 < radius f`), and `SharedConstituent` holds. The paragraph about quark–lepton or cross-generation transitions is interpretation only, and nothing in the formal result says anything about transitions. Still, the claim does not go beyond what `Result` says.
- **FROM_WILD: NO.** Neither part depends on physics. Both come from definitions and basic math.
  - **Part 1 (positive radius)** follows from the modelling rule `pointlike_iff` (radius = 0 ↔ exactly 1 constituent) plus the hypothesis that every fermion has at least 2 constituents, and `radius_nonneg`. The "size" was defined so that size means "more than one constituent." Part 1 just reads that definition back.
  - **Part 2 (shared constituent)** is the pigeonhole principle. The hypothesis says fewer than 12 species are used, `content_ne` says every content is nonempty, and so two of the 12 fermions must share a species. The hypothesis's own second condition (`card < 12`) is a counting statement, and the result is just what that condition means. It's a restatement, not a consequence of compositeness. Physics plays no role: any 12 nonempty sets drawn from fewer than 12 labels must overlap.
  - Neither part uses the charge constraint, the masses, or the generation structure. The result can't tell preons apart from any other way of labelling 12 items with fewer than 12 tags.
- **NOVELTY: KNOWN.** Preon models are built on exactly this "economy" idea. In the rishon model, two preons (T, V) and their antiparticles build every fermion, so constituents are shared by design (for example, the electron is T̄T̄T̄ and the u quark is TTV). Finite size of composites is the textbook meaning of a compositeness scale Λ, and it's what the LHC contact-interaction searches test. Nothing new here.
- **Verdict:** Not worth keeping. The result is a definitional unfolding plus pigeonhole, and it is trivially implied by the way the hypothesis was written.

Search run: "preon models economy fewer constituents than quarks and leptons shared constituents rishon" (standard mode).

Sources:
- [Rishon model (Wikipedia)](https://en.wikipedia.org/wiki/Rishon_model)
- [Preon (Wikipedia)](https://EN.wikipedia.com/wiki/Preon)
- [The Harari–Shupe preon model and nonrelativistic quantum phase space, arXiv:0803.0223](https://arxiv.org/pdf/0803.0223)
- [arXiv:hep-ph/9904493](https://arxiv.org/pdf/hep-ph/9904493)
- [Supersymmetric Extension of Preonic Models, arXiv:1708.01811](https://arxiv.org/pdf/1708.01811)
