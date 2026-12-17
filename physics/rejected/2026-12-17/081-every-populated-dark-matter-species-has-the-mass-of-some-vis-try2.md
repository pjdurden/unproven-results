# Every populated dark-matter species has the mass of some visible particle, feels no visible force, and has its own force with the same coupling

- Hypothesis: #81 A mirror universe shares our space ([file](../../hypotheses/081-a-mirror-universe-shares-our-space.md), [Lean](../../formal/H081.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [081-every-populated-dark-matter-species-has-the-mass-of-some-vis-try2.lean](081-every-populated-dark-matter-species-has-the-mass-of-some-vis-try2.lean)

## Result
Take any non-ordinary species with positive cosmological abundance. Then there is an ordinary species p with the following properties:
1. The dark species has exactly p's mass. So the mass of every populated dark-matter species is a mass already found in the visible spectrum.
2. The dark species has zero coupling to every visible force.
3. For every visible force f there is a non-visible force g. The dark species couples to g with exactly the strength that p couples to f.

So dark matter cannot sit at an arbitrary new mass scale, and it cannot carry any visible charge. Also, whenever its partner p is charged under some visible force, the dark matter interacts with itself through a hidden force as strongly as visible matter does. It is therefore self-interacting and not collisionless. This is claimed for every dark species that is actually populated, not just for the twins named by the hypothesis.

## How it follows from the hypothesis
1. Let D be the set of non-ordinary species and S the image of the ordinary species under the twin map σ. Every twin is non-ordinary, so S ⊆ D.
2. σ is injective on the ordinary species. So the sum of abundances over S equals the sum of twin abundances over the ordinary species. The hypothesis sets that sum equal to the dark-matter density.
3. By definition, the dark-matter density is the sum of abundances over all of D. Splitting D into S and D \ S, the abundances in D \ S must sum to zero.
4. Abundances are nonnegative, so every species in D \ S has zero abundance. A populated dark species d therefore lies in S, which means d = σ p for some ordinary p.
5. The mass clause gives mass(d) = mass(p).
6. The decoupling clause gives charge(d, f) = 0 for every visible force f.
7. Set g = τ f. It is a non-visible force, and the charge-mirroring clause gives charge(d, g) = charge(p, f).

## Why the hypothesis is needed
Without the hypothesis, nothing ties dark species to the visible ones. The counterexample world has one visible species of mass 1 and one dark species of mass 2, and the dark species carries all the dark matter. That populated dark species has a mass no visible particle has, so the Result fails. The proof needs every clause it uses: the abundance identity and the injectivity of σ (steps 2 to 4), mass equality (step 5), the decoupling of twins from visible forces (step 6), and the mirror forces with mirrored charges (step 7).

```lean
/-- Every dark species with positive abundance has a visible partner `p` of the same mass.
It is neutral under every visible force, and for each visible force `f` it couples to some
non-visible force with exactly the strength that `p` couples to `f`. -/
def Result (w : World) : Prop :=
  ∀ d ∈ w.species \ w.ordinary, 0 < w.abundance d →
    ∃ p ∈ w.ordinary, w.mass d = w.mass p ∧
      ∀ f ∈ w.ordinaryForces, w.charge d f = 0 ∧
        ∃ g ∈ w.forces \ w.ordinaryForces, w.charge d g = w.charge p f
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**1. MATCH (NO).** Points 1–3 of the English claim match `Result`. The rest of the write-up claims more than `Result` says:
- **"Self-interacting and not collisionless."** `Result` only says that `charge d g = charge p f` for some non-visible force label `g`. It says nothing about scattering, cross-sections, number densities, whether `g` is long-range or massless, or dark–dark interactions. Collisionality isn't in the model. Also, `charge p f` can be 0 for every `f`, so the "whenever p is charged" condition can make the conclusion empty.
- **"Its own force."** The `g` it gets is only *some* non-visible label, and different `f` can give the same `g`. Nothing in the model says it is a separate gauge force.
- **"Cannot sit at an arbitrary new mass scale."** This holds only in the sense that the mass equals some visible mass. That is fine, but it adds nothing to the hypothesis.
- **The "why the hypothesis is needed" counterexample doesn't match the Lean.** The English describes one visible species of mass 1 and a dark species of mass 2. In `notAlways`, every mass is 1 (`mass := fun _ => 1`), and the hypothesis fails because there is no mirror force (`forces = ordinaryForces = {0}`). It does not fail on mass. So the stated reason for needing the hypothesis is not what Lean checked.

**2. FROM_WILD (NO).** `Result` is the hypothesis's own clauses (twin mass equality, decoupling, mirrored charges) read back through σ and τ. The only step that isn't immediate is bookkeeping:
- The twins' abundances add up to all of the dark matter.
- σ is injective and abundances are ≥ 0.
- So every dark species with positive abundance is some σ p.

That is a pigeonhole-style fact about sums of non-negative terms, and it uses the "mirror matter is all of DM" clause only as an accounting identity. The physical content all comes from the definitions and the assumptions written into the hypothesis. This is a restatement with a trivial lemma attached, not a consequence of the wild idea.

**3. NOVELTY (KNOWN).** In the standard mirror-matter literature:
- Mirror particles have exactly the masses of their ordinary partners (m_e′ = m_e, m_p′ = m_p).
- They are neutral under ordinary gauge forces apart from a tiny kinetic mixing.
- They carry mirror charges of the same size.
- Mirror DM is the textbook example of dissipative, self-interacting dark matter.

All of this is in Foot's reviews. One wrinkle: real mirror models allow photon–mirror-photon kinetic mixing (ε ~ 10⁻⁹), which makes mirror particles carry tiny visible charge. The exact "zero coupling" in `Result` is a modelling idealisation, not a finding.

Search: "mirror matter dark matter same masses as ordinary particles self-interacting dissipative Foot".

Sources:
- [Foot, Mirror dark matter review, arXiv:1401.3965](https://arxiv.org/pdf/1401.3965v1) (mass relations, mirror partners, dissipative self-interactions)
- [Foot & Silagadze, arXiv:1306.1305](https://www.arxiv.org/pdf/1306.1305) (dissipative hidden sectors with an unbroken U(1)′)
- [arXiv:1208.6022](https://arxiv.org/abs/1208.6022) (kinetic mixing ε ~ 10⁻⁹)
- [arXiv:1707.02528](https://arxiv.org/abs/1707.02528v1)
- [arXiv:astro-ph/0407522](https://arxiv.org/pdf/astro-ph/0407522)
- [arXiv:0706.2694](https://arxiv.org/abs/0706.2694) (source given in the hypothesis)

Verdict: not worth keeping. The result is the hypothesis repackaged, the English overclaims, and the content is textbook mirror-matter phenomenology.
