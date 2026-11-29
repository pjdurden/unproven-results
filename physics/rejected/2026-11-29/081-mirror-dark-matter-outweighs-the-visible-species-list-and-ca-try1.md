# Mirror dark matter outweighs the visible species list and carries a force we cannot feel

- Hypothesis: #81 A mirror universe shares our space ([file](../../hypotheses/081-a-mirror-universe-shares-our-space.md), [Lean](../../formal/H081.lean))
- Date: 2026-11-29
- Status: REJECTED
- Lean: [081-mirror-dark-matter-outweighs-the-visible-species-list-and-ca-try1.lean](081-mirror-dark-matter-outweighs-the-visible-species-list-and-ca-try1.lean)

## Result
Assume every ordinary particle has a mirror twin and that the mirror particles make up all of the dark matter. Then in any such world:

1. **Species count.** There are at least as many dark (non-ordinary) species as ordinary ones.
2. **Mass total.** Add up the rest masses of all dark species. That total is at least the sum of the rest masses of all ordinary species.
3. **Hidden force.** Suppose some ordinary particle couples to some ordinary force, so visible matter interacts at all. Then dark matter cannot be collisionless. There is a force outside the ordinary forces, and some dark species couples to it with nonzero charge. Every ordinary particle has exactly zero charge under that force, so no visible detector can feel it directly.

## How it follows from the hypothesis
1. Unpack the hypothesis to get the twin map σ on particles and τ on forces, with their stated properties.
2. Every twin σ p is a dark species, so the image `σ(ordinary)` lies inside `species \ ordinary`.
3. σ is injective on the ordinary species. So that image has exactly as many elements as the ordinary set. Since the image sits inside the dark set, the species count follows.
4. Mass total:
   - Twins have equal mass, so the sum of `mass p` over the ordinary species equals the sum of `mass (σ p)`.
   - Because σ is injective, that equals the sum of `mass` over the image `σ(ordinary)`.
   - Masses are nonnegative, and the image sits inside the dark set. Adding the remaining dark species can only increase the sum, which gives the mass bound.
5. Hidden force: suppose `charge p f ≠ 0` for some ordinary p and some ordinary force f.
   - Take the force g = τ f. It lies outside the ordinary forces.
   - Take the species q = σ p. It is a dark species.
   - Charge symmetry gives `charge (σ p) (τ f) = charge p f ≠ 0`.
   - The blindness clause says every ordinary p' has `charge p' (τ f) = 0`.

## Why the hypothesis is needed
Take a world with species {0,1,2}, where 0 and 1 are ordinary. The single dark species 2 carries all of the (positive) dark-matter density. Every World axiom holds, yet there are 2 ordinary species and only 1 dark one, so the species count fails. Nothing in the bare World structure forces the dark sector to be as large or as rich as the visible one. The twin map is what supplies that.

```lean
def Result (w : World) : Prop :=
  w.ordinary.card ≤ (w.species \ w.ordinary).card ∧
  (∑ p ∈ w.ordinary, w.mass p) ≤ (∑ q ∈ w.species \ w.ordinary, w.mass q) ∧
  ((∃ p ∈ w.ordinary, ∃ f ∈ w.ordinaryForces, w.charge p f ≠ 0) →
    ∃ g ∈ w.forces \ w.ordinaryForces, ∃ q ∈ w.species \ w.ordinary,
      w.charge q g ≠ 0 ∧ ∀ p ∈ w.ordinary, w.charge p g = 0)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Why MATCH is NO.** The English says more than Result does.
  - The title says dark matter "outweighs" the visible sector, which means strictly more. Result only proves ≤, and the body says "at least".
  - Item 3 says "dark matter cannot be collisionless". Result says nothing about collisions, dark self-interaction or dynamics. It only proves that some dark species has a nonzero charge under some non-ordinary force g.
  - "No visible detector can feel it directly" is an interpretation that Result doesn't contain.
  - The summary also says the result relies on mirror matter being "all of the dark matter". That clause (the abundance sum equalling dmDensity) is never used in the proof.

- **Why FROM_WILD is NO.** Result is just the hypothesis unpacked.
  - **Species count:** σ is injective and maps ordinary species into the dark set, so the dark set has at least as many members. That is plain finite-set counting.
  - **Mass:** twins have equal masses and masses are nonnegative, so this is the same injection argument applied to sums.
  - **Hidden force:** this copies the charge-symmetry and blindness conditions, using g = τ f and q = σ p.
  - Every part is a weaker restatement of what the definition assumes. No physics content is derived. The abundance and dark-matter clause, which is the actual dark-matter part of the hypothesis, plays no role. The "why the hypothesis is needed" counterexample only shows that the World structure is unconstrained. It doesn't show that Result depends on anything non-trivial.

- **Why NOVELTY is KNOWN.** Mirror matter literature already builds in that every particle has a mirror partner of the same mass, mirror gauge forces that ordinary matter can't feel (apart from gravity and kinetic mixing), and dark matter that interacts with itself. Searched: "mirror matter dark matter mirror particles same masses mirror gauge forces invisible to ordinary matter self-interacting". Relevant results:
  - [Foot review, arXiv 1401.3965](https://arxiv.org/pdf/1401.3965v1)
  - [Ciarcelluti, arXiv 1102.5530](https://arxiv.org/pdf/1102.5530)
  - [Ciarcelluti & Wallemacq, arXiv 1211.5354](https://arxiv.org/pdf/1211.5354)
  - [Foot, arXiv astro-ph/0407623](https://arxiv.org/pdf/astro-ph/0407623)
  - [Wikipedia: Mirror matter](https://en.wikipedia.org/wiki/Mirror_matter)

**Verdict:** discard. Result is a restatement of the definition, and the English overstates it ("outweighs", "cannot be collisionless").
