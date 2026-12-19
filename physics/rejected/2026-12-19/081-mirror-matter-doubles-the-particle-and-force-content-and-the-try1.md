# Mirror matter doubles the particle and force content, and the dark matter includes a mass-twin of a visible particle that no visible force acts on

- Hypothesis: #81 A mirror universe shares our space ([file](../../hypotheses/081-a-mirror-universe-shares-our-space.md), [Lean](../../formal/H081.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [081-mirror-matter-doubles-the-particle-and-force-content-and-the-try1.lean](081-mirror-matter-doubles-the-particle-and-force-content-and-the-try1.lean)

## Result
Take any world where the mirror-matter hypothesis holds. Then three things are true:
1. There are at least twice as many particle species as visible species: 2·|ordinary| ≤ |species|.
2. There are at least twice as many gauge forces as visible forces: 2·|ordinaryForces| ≤ |forces|.
3. At least one non-ordinary species has strictly positive cosmological abundance, has exactly the same mass as some visible species, and has zero coupling to every visible force. So the observed dark matter must contain a particle as heavy as a known particle, and none of the known forces can detect it.

The World structure says nothing about any of these. It only says that some invisible density exists.

## How it follows from the hypothesis
1. Unpack the hypothesis to get the twin map σ, the mirror-force map τ, injectivity of each, the fact that each maps into the non-ordinary part, mass equality, the charge relations, and the dark-matter sum rule.
2. Counting lemma `double_card`: suppose g is injective on o ⊆ s and sends o into s \ o. Then the image of o has |o| elements and sits inside s \ o. Also |s \ o| + |o| ≤ |s|. Together these give 2|o| ≤ |s|.
3. Apply the counting lemma with σ on the species to get claim 1, and with τ on the forces to get claim 2.
4. The sum rule says the abundances of the twins σ p add up to the dark-matter density, which is positive. Suppose every twin had abundance ≤ 0. Then the sum would be ≤ 0, a contradiction. So some ordinary p has abundance(σ p) > 0.
5. That twin q = σ p is non-ordinary (σ maps into species \ ordinary). It has the same mass as p, and charge(q, f) = 0 for every ordinary force f. This is claim 3.

## Why the hypothesis is needed
Use the world from `notAlways`: species {0, 1}, one visible species, and a single force that is itself the visible one. It satisfies every World axiom, including positive dark matter. But 2·|ordinaryForces| = 2 > 1 = |forces|, so claim 2 fails. A bare dark-matter density puts no limit on how many forces exist. Only the mirror pairing does.

```lean
/-- Consequences of a mirror sector: the particle and force content at least doubles, and
some species with positive dark-matter abundance has the mass of a visible species and no
coupling to any visible force. -/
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
- **Match.** The English matches Result. One small overreach: "doubles" should say "at least doubles", since Result only gives ≥ (2·|ordinary| ≤ |species|, and the same for forces). The phrase "none of the known forces can detect it" means only zero charge under the ordinary forces. Gravity isn't modelled, so that is fine. Neither point is a real mismatch.
- **From wild: NO.** Result just restates the Hypothesis after a little bookkeeping:
  - Claims 1 and 2 are a standard counting fact. If a map is injective on o and sends o into s \ o, then 2|o| ≤ |s|. The Hypothesis supplies exactly that map (σ for species, τ for forces), so the content was assumed, not derived.
  - Claim 3 is a pigeonhole step. A sum of nonnegative terms that equals a positive number has a positive term. The mass equality and zero visible charge of that term are copied straight from the Hypothesis.
  - The physics content (mirror twins of equal mass, blind to visible forces, making up the dark matter) is in the definition, so nothing new about mirror matter comes out. The `notAlways` example only shows that World by itself doesn't imply Result. It doesn't show that Result depends on any non-trivial use of the hypothesis.
  - It is also weaker than what the literature uses. It ignores the parity symmetry, kinetic mixing, neutron–mirror-neutron oscillation and mirror stars, which are the testable parts.
- **Novelty: KNOWN.** That mirror matter doubles the particle content, with same-mass twins that don't feel ordinary forces and make up the dark matter, is the textbook statement of the model (Foot, Berezhiani, Wikipedia). The Lean Result is a cut-down version of that definition.
- **Searches:** I ran one: "mirror matter dark matter doubles particle content mirror twin same mass no ordinary interactions". Sources: [Wikipedia: Mirror matter](https://Www.Wikipedia.org/wiki/Mirror_matter), [Foot, Mirror dark matter review, arXiv:1401.3965](https://arxiv.org/pdf/1401.3965), [Cosmology with Mirror Dark Matter, arXiv:1102.5530](https://arxiv.org/pdf/1102.5530), [Review of Neutral Naturalness, arXiv:2203.05531](https://arxiv.org/pdf/2203.05531).
- **Verdict:** not worth keeping.
