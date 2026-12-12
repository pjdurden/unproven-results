# Under mirror matter, every dark species with positive abundance is neutral to visible forces, has a visible particle's mass, and there are at most as many of them as visible species

- Hypothesis: #81 A mirror universe shares our space ([file](../../hypotheses/081-a-mirror-universe-shares-our-space.md), [Lean](../../formal/H081.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [081-under-mirror-matter-every-dark-species-with-positive-abundan-try2.lean](081-under-mirror-matter-every-dark-species-with-positive-abundan-try2.lean)

## Result
Call a species "abundant dark" if it is not ordinary and its abundance is positive. In every world where the mirror hypothesis holds:

1. There are at most as many abundant dark species as there are ordinary species.
2. Each abundant dark species has exactly the mass of some visible particle.
3. Each abundant dark species has zero charge under every visible force.

So no other dark component can contribute any density, whether it is a WIMP, an axion, a sterile neutrino or a primordial relic. This holds even if the world contains many extra non-ordinary species. Any dark species that is not a mirror twin must have zero abundance. The dark-matter mass spectrum is therefore a sub-spectrum of the visible one, and no dark matter that actually exists couples directly to visible forces. The previous result said only that one such twin exists. This result covers every species that actually carries dark matter.

## How it follows from the hypothesis
1. Take the twin map σ. Let T = σ(ordinary). Every twin lies in species \ ordinary, so T ⊆ species \ ordinary.
2. σ is injective on the ordinary species, so the sum of abundances over T equals the sum over ordinary p of abundance(σ p). The hypothesis says this equals the dark-matter density.
3. The definition of dark matter says the density is also the sum over all of species \ ordinary. Split that sum into the part over T and the part over (species \ ordinary) \ T. Comparing with step 2 shows the second part sums to zero.
4. All abundances are non-negative, so every non-ordinary species outside T has abundance exactly zero.
5. So every abundant dark species lies in T, and the abundant dark set is a subset of σ(ordinary). That gives card ≤ |T| ≤ |ordinary|.
6. Each abundant dark species is therefore σ p for some ordinary p. The hypothesis gives it p's mass and zero charge under every ordinary force.

## Why the hypothesis is needed
Take a world with species {0, 1}, ordinary {0}, a single force 0, and all charges equal to 1. All the dark matter is in species 1. The world satisfies every axiom of `World`. But species 1 is an abundant dark species with charge 1 under the visible force 0, so `Result` fails. Without the mirror hypothesis, dark matter can couple to visible forces and can come from any species at all.

```lean
/-- The dark species that actually carry density: non-ordinary species with positive abundance. -/
def abundantDark (w : World) : Finset ℕ :=
  (w.species \ w.ordinary).filter (fun q => 0 < w.abundance q)

/-- Every dark species with positive abundance copies a visible mass and is neutral under all
visible forces, and there are no more of them than visible species. -/
def Result (w : World) : Prop :=
  (abundantDark w).card ≤ w.ordinary.card ∧
  ∀ q ∈ abundantDark w, (∃ p ∈ w.ordinary, w.mass q = w.mass p) ∧
    ∀ f ∈ w.ordinaryForces, w.charge q f = 0
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English goes further than `Result`. `Result` proves three things about each non-ordinary species with positive abundance: it has the mass of some ordinary species, it has zero charge under the ordinary forces, and the count is at most |ordinary|. It does not prove that such a species is a mirror twin, σ p. The English says "any dark species that is not a mirror twin must have zero abundance" and "no other dark component can contribute any density, whether WIMP, axion, sterile neutrino…". `Result` doesn't rule any of those out. A WIMP or axion that happens to share a visible mass and carries no visible charge satisfies `Result`. The English also rests on parts of the model that the "Why the hypothesis is needed" section relies on but `Result` never uses: the mirror forces τ, and the charges under them.
- **FROM_WILD:** This is bookkeeping, not physics. The hypothesis states outright that the twins' abundances add up to the whole of `dmDensity` (all of the dark matter). The model defines `dmDensity` as the sum over all non-ordinary species, and every abundance is at least zero. So every other non-ordinary species must have zero abundance; that is just a property of sums of non-negative numbers. The mass equality and neutrality are copied straight from the hypothesis's clauses. The bound card ≤ |ordinary| holds because the image of a map is never larger than its domain. None of this depends on mirror physics: no parity symmetry, no mirror stars, no neutron-to-mirror-neutron oscillation, no kinetic mixing. It amounts to the definition "mirror matter is all of the DM" unpacked. Change "mirror" to any label in the model and the same result holds.
- **NOVELTY:** Searched "mirror matter dark matter mirror particles same masses as ordinary particles neutral to ordinary forces Foot review". The standard formulation already says this. In mirror dark matter, the mirror particles have the same masses as the ordinary ones (m_e′ = m_e, m_p′ = m_p) and couple only through gravity and small kinetic mixing. The dark matter is assumed to be those mirror particles, so its masses are visible masses by construction. It is a direct restatement of the starting assumption, so it counts as known. Sources: [Foot 2014 review, arXiv:1401.3965](https://arxiv.org/abs/1401.3965v1), [Foot 2004, astro-ph/0407623](https://arxiv.org/abs/astro-ph/0407623), [hep-ph/0207175](https://arxiv.org/pdf/hep-ph/0207175), [Wikipedia: Mirror matter](https://Www.Wikipedia.org/wiki/Mirror_matter), [arXiv:0706.2694](https://www.arxiv.org/pdf/0706.2694).
- **Verdict:** Not worth keeping. The English claims more than was proved. The proved content only uses the hypothesis to tag which species are dark. It falls out of the clause that the twins make up all of the dark matter, plus non-negative abundances.
