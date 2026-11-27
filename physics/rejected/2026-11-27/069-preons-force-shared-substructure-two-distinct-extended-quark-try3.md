# Preons force shared substructure: two distinct extended quarks or leptons have a common constituent

- Hypothesis: #69 Quarks and electrons are composite ([file](../../hypotheses/069-quarks-and-electrons-are-composite.md), [Lean](../../formal/H069.lean))
- Date: 2026-11-27
- Status: REJECTED
- Lean: [069-preons-force-shared-substructure-two-distinct-extended-quark-try3.lean](069-preons-force-shared-substructure-two-distinct-extended-quark-try3.lean)

## Result
In any world that satisfies the preon hypothesis, two different quarks or leptons share at least one basic constituent species. Both of them also have a nonzero spatial size.

This shared building block has a physical consequence. Any contact interaction from the preon binding dynamics (the "compositeness scale" Λ probed in LHC dilepton and dijet searches) must couple two distinct members of the fermion spectrum through a common preon. In a composite world the fermions cannot be built from private, unrelated components.

## How it follows from the hypothesis
1. Every fermion has nonempty content (`content_ne`). So for each fermion `f` we can choose one constituent `pick f` that occurs in `w.content f`.
2. Each chosen constituent belongs to `constituentsUsed w`, the union of the supports of all the contents. So `pick` is a map from the 12 fermions into that finite set.
3. The hypothesis's "fewer, more basic species" clause gives `|constituentsUsed w| < 12 = |Fermion|`. By the pigeonhole principle, two distinct fermions `f ≠ g` are sent to the same species `b`, which therefore lies in both contents.
4. The hypothesis's bound-state clause gives `2 ≤ card (content f)`. By `pointlike_iff`, the radius is zero only when the content has exactly one element. So `radius f ≠ 0`, and since `radius_nonneg` gives `radius f ≥ 0`, we get `0 < radius f`. The same holds for `g`.

## Why the hypothesis is needed
In the Standard-Model-like `elementaryWorld`, every fermion is its own pointlike basic field. Every radius is 0 and no two fermions share a constituent, so `Result` fails.

The sharing part depends on the substantive "fewer species" clause, not just on "has at least two parts." Suppose each of the 12 fermions were a bound state of its own pair of private preons (24 species in total). Every fermion would be composite, yet no constituent would be shared. Only having fewer species than fermions forces the overlap.

```lean
/-- Two distinct quarks/leptons share a basic constituent species, and both are spatially
extended (nonzero radius). -/
def Result (w : World) : Prop :=
  ∃ f g : Fermion, f ≠ g ∧ (∃ b, b ∈ w.content f ∧ b ∈ w.content g) ∧
    0 < w.radius f ∧ 0 < w.radius g
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The "Result" sentence in the English matches the Lean `Result`: two different fermions share a basic species, and both have a radius greater than zero. The English then goes further. It says that "any contact interaction from the preon binding dynamics … must couple two distinct members of the fermion spectrum through a common preon," and that composite fermions "cannot be built from private, unrelated components." The Lean model has no dynamics, no contact operators and no Λ. Its radius is a free real number tied to the constituent count only by the `pointlike_iff` axiom. So that physics paragraph is claimed without any formal backing, and the match is not exact.
- **FROM_WILD:** Neither half of `Result` depends on anything physically wild.
  - **Sharing:** This is the pigeonhole principle applied to the hypothesis's own clause "fewer basic species (<12) than fermions (12)," plus the modelling assumption that every content is nonempty. If 12 nonempty sets are drawn from fewer than 12 elements, two of them must overlap. That is a restatement of "fewer species" as a counting fact.
  - **Radius:** "At least 2 constituents" plus `pointlike_iff` (a modelling axiom saying radius is 0 exactly when there is 1 constituent) gives radius > 0 by definition.
  - Nothing about compositeness scales, binding or generations is used. The hypothesis is used only as a definition.
- **NOVELTY:** That preon models make quarks and leptons share constituents is the whole point of the original proposals. For example, the Harari–Shupe rishon model builds all fermions from two preons (T, V) and their antiparticles. The literature also already discusses the consequences of shared constituents: p→e⁺X decays, the quark–lepton charge relation Σq = 0, and contact-interaction bounds on Λ. The pigeonhole content is trivial. Searched: "preon models quarks and leptons share common constituents rishon contact interaction compositeness scale."
  - https://www.phy.olemiss.edu/~luca/Topics/part/composite.html
  - https://arxiv.org/pdf/hep-ph/9904493
  - https://arxiv.org/pdf/hep-ph/9709227v2
  - https://arxiv.org/pdf/1112.0181
  - https://en.wikipedia.org/wiki/Preon
- **Verdict:** Not worth keeping. It is a tautology dressed up as physics, and the physical consequence it claims is not formalized.
