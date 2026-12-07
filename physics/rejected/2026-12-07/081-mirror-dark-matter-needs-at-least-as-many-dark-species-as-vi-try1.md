# Mirror dark matter needs at least as many dark species as visible ones and lives in a visible-mass, visible-sized dark sector

- Hypothesis: #81 A mirror universe shares our space ([file](../../hypotheses/081-a-mirror-universe-shares-our-space.md), [Lean](../../formal/H081.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [081-mirror-dark-matter-needs-at-least-as-many-dark-species-as-vi-try1.lean](081-mirror-dark-matter-needs-at-least-as-many-dark-species-as-vi-try1.lean)

## Result

In any world where the mirror hypothesis holds:

1. At least half of all particle species are dark: `2 · |ordinary| ≤ |species|`.
2. At least half of all gauge forces are dark: `2 · |ordinaryForces| ≤ |forces|`.
3. There is a set S of dark species with these properties:
   - S has no more members than the visible sector has species.
   - Every member of S has exactly the mass of some visible species.
   - S carries the whole dark matter density.
   - Every dark species outside S has zero cosmological abundance.

So the dark sector must be at least as rich as the visible one. Even so, all the dark matter sits in at most |ordinary| species, and their masses all come from the visible mass spectrum. Any other dark species is cosmologically empty.

## How it follows from the hypothesis

1. Take the twin map σ and the mirror-force map τ from the hypothesis.
2. Let S be the image of the ordinary species under σ. Every twin is non-ordinary, so S is a subset of species \ ordinary.
3. σ is injective on the ordinary species, so |S| = |ordinary|. S sits inside species \ ordinary, and `|species \ ordinary| + |ordinary| = |species|`. Together these give `2|ordinary| ≤ |species|`. The same argument applied to τ gives `2|ordinaryForces| ≤ |forces|` (helper lemma `two_card_le`).
4. `|S| ≤ |ordinary|` holds because an image is never larger than its domain.
5. Each member of S is σ p for some ordinary p. Twins have equal mass, so it has mass `mass p`.
6. σ is injective, so a sum over S equals the sum of `abundance (σ p)` over the ordinary species (`Finset.sum_image`). The hypothesis says that sum is the dark matter density.
7. Split the dark-matter sum as (sum over the dark species outside S) + (sum over S). The definition of dark matter says the total is dmDensity, and step 6 says the S part is also dmDensity. So the sum outside S is 0.
8. Abundances are nonnegative, so a zero sum means every term is zero. Every dark species outside S therefore has zero abundance.

## Why the hypothesis is needed

Take a world with species {0, 1}, ordinary species {0}, and a single force 0 that is ordinary. It has positive dark matter (species 1), so it is a valid World. But it has only one force, so `2 · |ordinaryForces| = 2 > 1 = |forces|`, and the Result fails. Without mirror forces, nothing makes the force spectrum double. The bound on species and the visible-mass condition on S are likewise false in general: a generic dark sector can have any number of species, with any masses, sharing the abundance.

```lean
/-- The dark sector is at least as rich as the visible one (in species and in forces),
yet all dark matter is carried by at most `|ordinary|` dark species, each with a visible
mass, and every other dark species is cosmologically empty. -/
def Result (w : World) : Prop :=
  2 * w.ordinary.card ≤ w.species.card ∧
  2 * w.ordinaryForces.card ≤ w.forces.card ∧
  ∃ S ⊆ w.species \ w.ordinary,
    S.card ≤ w.ordinary.card ∧
    (∀ q ∈ S, ∃ p ∈ w.ordinary, w.mass q = w.mass p) ∧
    ∑ q ∈ S, w.abundance q = w.dmDensity ∧
    ∀ q ∈ (w.species \ w.ordinary) \ S, w.abundance q = 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches Result clause by clause.
  - "At least as many dark species as visible ones" is the same as `2|ordinary| ≤ |species|`, since |dark| = |species| − |ordinary|.
  - The same holds for forces.
  - "Visible-sized" is `S.card ≤ |ordinary|`.
  - "Visible-mass" is the ∃ p clause on masses.
  - The abundance clauses are stated exactly.
  - Nothing extra is claimed.
- **From the wild part: no.** Result just unpacks the Hypothesis definition with elementary combinatorics. There is no physics in it.
  - An injective map from the ordinary species into the dark species gives |dark| ≥ |ordinary|. That is the image-cardinality bound, a pigeonhole-style fact. The same argument with τ gives the force bound.
  - Equal-mass twins become "S has visible masses" with no other step.
  - The Hypothesis already says the twins' abundances add up to the whole dark matter density. Together with nonnegativity and `dm_def`, the rest of the dark sector must then be empty. That is just rearranging finite sums.
  - The mirror-charge clauses (the actual "own forces" content) are never used except that τ lands outside `ordinaryForces`.
  - So Result restates the encoded assumptions in weaker form. Each conjunct is a direct consequence of one conjunct of the Hypothesis.
  - The "why the hypothesis is needed" counterexample only shows that the assumptions aren't vacuous. It doesn't show anything non-trivial follows from them.
  - One modelling point: the Hypothesis puts *all* dark matter in the twins. "Every other dark species is empty" is therefore assumed, not derived. It is a byproduct of the encoding, not a finding.
- **Novelty.** Standard mirror-matter literature already defines the mirror sector this way: an exact duplicate copy of the Standard Model, which doubles the particle and gauge content. It also has mirror masses equal to ordinary ones (m_e' = m_e) and makes mirror particles the dark matter. That is Result's whole content. One web search: "mirror matter … same masses … exact duplicate … doubling particle content".
  - [Wikipedia: Mirror matter](https://Www.Wikipedia.org/wiki/Mirror_matter)
  - [Foot, arXiv:1401.3965](https://arxiv.org/pdf/1401.3965)
  - [arXiv:1102.5530](https://arxiv.org/pdf/1102.5530)
  - [arXiv:1211.5354](https://arxiv.org/pdf/1211.5354)
- **Verdict:** not worth keeping. It is tautological and already known.
