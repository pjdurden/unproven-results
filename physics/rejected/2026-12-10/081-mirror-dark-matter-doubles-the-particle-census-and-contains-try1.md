# Mirror dark matter doubles the particle census and contains a visible-mass species that ordinary forces cannot detect

- Hypothesis: #81 A mirror universe shares our space ([file](../../hypotheses/081-a-mirror-universe-shares-our-space.md), [Lean](../../formal/H081.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [081-mirror-dark-matter-doubles-the-particle-census-and-contains-try1.lean](081-mirror-dark-matter-doubles-the-particle-census-and-contains-try1.lean)

## Result
In any world where the mirror hypothesis holds, two things are true.

1. There are at least twice as many particle species as ordinary species.
2. At least one dark species has positive cosmological abundance, has exactly the mass of some ordinary particle, and has zero coupling to every ordinary force.

So the dark matter cannot be one exotic particle with a new mass scale. At least one particle that is actually present in the cosmos weighs the same as a known visible particle, yet ordinary forces cannot see it at all.

## How it follows from the hypothesis
1. Unpack the hypothesis to get the twin map σ. σ is injective on ordinary species and sends each of them to a non-ordinary species. It preserves mass, and twins have zero ordinary charge. The twins' abundances add up to the dark-matter density.
2. The image of σ is disjoint from the ordinary species, because every twin is non-ordinary. It also lies inside the full species set.
3. Since σ is injective, its image has as many elements as the ordinary set. The union of the ordinary set and the image has empty intersection, so its size is the sum of the two sizes. That union fits inside the species set, which gives 2·|ordinary| ≤ |species|.
4. The twins' abundances sum to the dark-matter density, which is strictly positive. If every twin's abundance were ≤ 0, the sum would be ≤ 0, which is a contradiction. So some ordinary p has abundance(σ p) > 0.
5. That twin q = σ p is non-ordinary and has positive abundance. Mass preservation gives mass q = mass p. The blindness clause gives charge q f = 0 for every ordinary force f.

## Why the hypothesis is needed
Take a world with one ordinary species 0 and one dark species 1 (abundance 1, dark density 1), one force 0, and every coupling equal to 1. Every consistency axiom of `World` holds there. But the only dark species couples to the ordinary force, so part 2 fails. Without the mirror hypothesis, nothing forces dark matter to be invisible to ordinary forces, and nothing ties its mass to the visible spectrum.

```lean
/-- Mirror-sector signature: the species count is at least doubled, and some dark species
present in the cosmos has a visible particle's mass while being blind to all ordinary forces. -/
def Result (w : World) : Prop :=
  2 * w.ordinary.card ≤ w.species.card ∧
  ∃ q ∈ w.species \ w.ordinary, 0 < w.abundance q ∧
    (∃ p ∈ w.ordinary, w.mass q = w.mass p) ∧
    ∀ f ∈ w.ordinaryForces, w.charge q f = 0
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The two numbered claims do match `Result`: 2·|ordinary| ≤ |species|, plus a dark species with positive abundance, the mass of some ordinary species, and zero charge under every ordinary force. But the English then claims more than `Result` says. "So the dark matter cannot be one exotic particle with a new mass scale" is not in `Result`. `Result` is existential and allows other dark species with new masses. The stronger claim (all dark abundance sits on twins) only follows from the hypothesis together with `dm_def` and non-negative abundances, and `Result` never states it. "Ordinary forces cannot see it at all" is also a physics overreach. In the model it only means charge = 0 for the listed ordinary forces. Real mirror-matter models (Foot) keep photon–mirror-photon kinetic mixing and Higgs portal couplings. That mixing is exactly what Foot uses to explain direct-detection signals, so the "blind" clause misrepresents the literature it cites.
- **FROM_WILD:** `Result` is the hypothesis's own clauses read back out. Part 1 is the injectivity counting bound: an injective map into a disjoint subset doubles the count. Part 2 is "a positive sum of non-negative terms has a positive term", plus the mass and zero-charge clauses copied verbatim from the definition of σ. No physics is derived. The real wild content (mirror stars, n–n′ oscillation, cosmology, the experimental bounds) plays no role. It is a restatement of the definition, not a consequence of it.
- **NOVELTY:** The mirror sector as an exact copy of the ordinary one, with m_e′ = m_e, m_p′ = m_p, and mirror baryons as the dark matter, is the defining content of Foot's mirror dark matter papers. The "doubled particle content, same masses" signature is textbook mirror-matter material. Search: "mirror matter dark matter mirror particles same masses … Foot review". Sources: [arXiv:1401.3965](https://arxiv.org/abs/1401.3965v1), [astro-ph/0407623](https://arxiv.org/abs/astro-ph/0407623), [0706.2694](https://www.arxiv.org/pdf/0706.2694), [Wikipedia: Mirror matter](https://Www.Wikipedia.org/wiki/Mirror_matter).
- **Verdict:** Not worth keeping. It is a definitional tautology, and the English overstates it.
