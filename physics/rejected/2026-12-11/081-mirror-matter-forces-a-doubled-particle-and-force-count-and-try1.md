# Mirror matter forces a doubled particle and force count and a dark component that copies a visible mass and ignores visible forces

- Hypothesis: #81 A mirror universe shares our space ([file](../../hypotheses/081-a-mirror-universe-shares-our-space.md), [Lean](../../formal/H081.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [081-mirror-matter-forces-a-doubled-particle-and-force-count-and-try1.lean](081-mirror-matter-forces-a-doubled-particle-and-force-count-and-try1.lean)

## Result
Take any world where the mirror hypothesis holds. Three things follow:
1. There are at least twice as many particle species as ordinary species.
2. There are at least twice as many gauge forces as ordinary forces.
3. The dark sector contains a species with strictly positive cosmological abundance. Its mass equals the mass of some ordinary particle, and it has zero coupling to every ordinary force.

So the dark matter cannot be spread entirely over species that feel visible forces, or over species with masses unrelated to the visible spectrum. At least one dark species that actually carries density looks exactly like a visible particle on the scale and is completely dark to our forces.

## How it follows from the hypothesis
1. The twin map σ is injective on the ordinary species. So the image of the ordinary set under σ has as many elements as the ordinary set.
2. Every twin is non-ordinary. So this image is disjoint from the ordinary set, and both sets sit inside the set of all species. Their union therefore has twice the ordinary count and is no bigger than the whole species set. The same argument with the mirror-force map τ gives the doubling for forces.
3. The twins' abundances add up to the dark matter density, and observation says that density is positive. If every twin had abundance at most 0, the sum would be at most 0, which is a contradiction. So some twin σ p has positive abundance.
4. That twin is non-ordinary and has the same mass as p. Because twins are blind to ordinary forces, its charge under each ordinary force is 0.

## Why the hypothesis is needed
Without the hypothesis, the world's axioms allow a single visible force and nothing else. Take two species (one ordinary, one dark) and one force, which is ordinary. Then the number of forces, 1, is less than twice the number of ordinary forces, 2, so Result fails. Mirror forces are what push the force count up, and mirror twins carrying all the dark matter are what produce the positive-abundance, visibly-dark species with a matching mass.

```lean
/-- Mirror-sector signature: species and forces at least double the visible ones, and some
dark species with positive abundance has a visible particle's mass and no visible charge. -/
def Result (w : World) : Prop :=
  2 * w.ordinary.card ≤ w.species.card ∧
  2 * w.ordinaryForces.card ≤ w.forces.card ∧
  ∃ q ∈ w.species \ w.ordinary, 0 < w.abundance q ∧
    (∃ p ∈ w.ordinary, w.mass q = w.mass p) ∧
    ∀ f ∈ w.ordinaryForces, w.charge q f = 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English summary has the same three conjuncts as `Result`: species count ≥ 2×ordinary, force count ≥ 2×ordinary forces, and a non-ordinary species with positive abundance, a visible particle's mass and zero charge under every ordinary force. One sentence goes a little further: "dark matter cannot be spread entirely over species that feel visible forces, or over species with masses unrelated to the visible spectrum". As literally worded it is not quite what `Result` gives. `Result` gives one dark species with positive abundance, mass equal to some visible particle's, and zero visible charge. That species rules out both alternatives, so the paraphrase is a fair restatement and the overreach is minor.
- **FROM_WILD: NO.** `Result` is just the hypothesis's own clauses after a counting step and a sum step. Nothing physical is derived.
  - Doubling: σ is injective into `species \ ordinary`, so |σ(O)| = |O|. The image is disjoint from O and both sit inside `species`. That is plain finite-set cardinality, and the same holds for τ on forces.
  - Positive abundance: the hypothesis says Σ abundance(σ p) = dmDensity, and `dm_pos` says dmDensity > 0. A sum of non-negative terms that is positive has a positive term.
  - Equal mass and zero visible charge: these are conjuncts of `Hypothesis` copied into `Result` unchanged.
  - The only "wild" content (a full mirror copy carrying all the dark matter) is written into the definition. The result restates it, weakened to "≥" counts and "some twin". It is a special case of the hypothesis, with the modelling axiom `dm_pos` used to pick out a twin with positive abundance. No dynamics are involved: nothing about mirror stars, neutron–mirror-neutron oscillation, kinetic mixing, or Ω′/Ω. The "Why the hypothesis is needed" counterexample only shows that the hypothesis isn't a tautology. It doesn't make the result substantive.
- **NOVELTY: KNOWN.** That mirror matter means "a complete doubling of the number of particles", that mirror partners have the same masses (m_e′ = m_e, m_p′ = m_p), and that mirror particles don't feel ordinary forces and make up the dark matter, are the definitional premises of the Foot/Volkas/Berezhiani framework. They appear in the reviews below. Search used: "mirror matter every particle mirror partner doubled particle content same mass dark matter Foot review".
- **Verdict:** Not worth keeping. It is a correct but empty unpacking of the definition, with no physics content beyond the hypothesis itself.

Sources:
- [Foot, Mirror dark matter: Cosmology, galaxy structure and direct detection (arXiv:1401.3965)](https://arxiv.org/abs/1401.3965v1)
- [Foot, Experimental implications of mirror matter-type dark matter (astro-ph/0407623)](https://arxiv.org/abs/astro-ph/0407623)
- [Foot, Seven (and a half) reasons to believe in mirror matter (astro-ph/0102294)](https://arxiv.org/abs/astro-ph/0102294)
- [Foot, Does mirror matter exist? (hep-ph/0207175)](https://arxiv.org/pdf/hep-ph/0207175)
- [arXiv:0706.2694](https://www.arxiv.org/pdf/0706.2694)
- [Mirror matter ,  Wikipedia](https://Www.Wikipedia.org/wiki/Mirror_matter)
