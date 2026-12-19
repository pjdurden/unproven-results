# An ordinary-looking star that radiates more than its nuclear and gravothermal power, with the surplus below nH Eddington luminosities of its mass

- Hypothesis: #46 Some stars have black holes in their cores ([file](../../hypotheses/046-some-stars-have-black-holes-in-their-cores.md), [Lean](../../formal/H046.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [046-an-ordinary-looking-star-that-radiates-more-than-its-nuclear-try3.lean](046-an-ordinary-looking-star-that-radiates-more-than-its-nuclear-try3.lean)

## Result

In any World where the hypothesis holds, there is a star s and a time t in its stellar phase with three properties:

1. At t the star looks ordinary: its radius and luminosity are within the observational scatter of the main sequence values for its mass.
2. It radiates strictly more than it gets from nuclear burning plus the release of thermal and gravitational energy: Lnuc + Lgrav < L.
3. That surplus is strictly less than nH Eddington luminosities of the star's total mass: L − (Lnuc + Lgrav) < nH · 4πGcM/κ.

What this means physically: the model has fuel' = −Lnuc and therm' = −Lgrav. So in the stellar phase the star's internal reservoirs drain more slowly than its photon output would suggest. Such a star would show, for example, nuclear (neutrino) power below its photon luminosity while its surface looks normal. The size of this mismatch is capped by a bound that depends only on the star's own mass and the number of holes.

## How it follows from the hypothesis

1. Unpack the hypothesis. This gives a star s, a hole b, a capture time tc ≤ birth with b in the core throughout [tc, stop], and a time t in [birth, stop]. At t the star looks ordinary and 0 < Lacc(b, t).
2. Since tc ≤ birth ≤ t ≤ stop, the hole b is in the core at t.
3. Every term of the indicator sum in the energy balance is nonnegative, because Lacc = eff · acc · c² with eff ≥ 0 and acc ≥ 0.
4. Every term is strictly below E = 4πGcM(t)/κ:
   - A hole in the core obeys the Eddington bound Lacc ≤ 4πGc m/κ, and m < M (from m_lt). Multiplying by the positive factors 4πGc and 1/κ keeps the inequality strict.
   - A hole outside the core contributes 0, and E > 0 because M > 0.
5. A general lemma: if a finite sum has nonnegative terms that are each strictly below E, the sum is at least any single term and strictly below n · E. Apply it, singling out the term for b. Since b is in the core, that term equals Lacc(b, t).
6. Energy balance says L = Lnuc + Lgrav + (the sum). With step 5 this gives L − Lnuc − Lgrav ≥ Lacc(b, t) > 0, and L − Lnuc − Lgrav < nH · E.

## Why the hypothesis is needed

In the toy World demoW 0, the accretion strength is zero. There L = 1 = Lnuc + Lgrav at every time, so no star radiates more than its internal sources, and Result fails. The axioms alone allow every star to be powered only by nuclear and gravothermal energy. The surplus exists only because an ordinary-looking star has a captured hole in its core that is actively accreting. The Eddington axiom and m_lt then cap that surplus in terms of the star's own mass.

```lean
/-- Some star, at some time in its stellar phase, looks like a main sequence star, radiates
strictly more than its nuclear plus thermal-gravitational power, and the surplus is below
`nH` Eddington luminosities of the star's total mass. -/
def Result (w : World) : Prop :=
  ∃ (s : Fin w.D.nS) (t : ℝ), t ∈ Set.Icc (w.D.birth s) (w.D.stop s) ∧
    w.D.OrdinaryLooking s t ∧
    w.D.Lnuc s t + w.D.Lgrav s t < w.D.L s t ∧
    w.D.L s t - (w.D.Lnuc s t + w.D.Lgrav s t) <
      (w.D.nH : ℝ) * (4 * Real.pi * w.D.G * w.D.c * w.D.M s t / w.D.kappa)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim states Result correctly. There is an ordinary-looking star at some time t in its stellar phase with Lnuc + Lgrav < L, and the surplus is below nH · 4πGcM/κ. One small slip in the gloss: the bound also depends on G, c and κ, not "only on the star's own mass and the number of holes." But those are model constants, so I don't count it as overclaiming.
- **Why it doesn't rest on the wild part.** The proof uses `Primordial` and almost all of `CapturedAtBirth` only to get "hole b is in the core at t." It never uses that the hole is primordial or that it was captured at birth. Any hole in the core that is accreting with Lacc > 0, whatever its origin, gives the same result. After that, the conclusion follows directly from the modelling axioms:
  - `energy` turns "part of L comes from accretion" into L − Lnuc − Lgrav > 0. That is just a restatement of the hypothesis's clause 0 < Lacc < L.
  - `eddington` plus `m_lt` give the upper bound.
- **The upper bound is weak and comes only from the axioms.** It assumes the worst case, where every one of the nH holes, ordinary or primordial, sits in the core at the Eddington limit with m just under M. It is a bookkeeping limit, not physics.
- **The demoW 0 contrast is empty.** It shows only that the axioms allow zero accretion. It does not show that the wild content does any work.
- **Verdict.** This is the hypothesis's "accretion contributes luminosity" clause pushed through the energy-balance axiom, plus a crude Eddington cap. The primordial origin and the capture at birth play no role. Not worth keeping.
- **Novelty.** Eddington-capped accretion luminosity as an extra power source next to nuclear burning is the standard setup of the Hawking-star models. Bellinger et al. (2023) cap the hole's luminosity at the lesser of the convection-limited Bondi luminosity and the Eddington limit, and add it as an inner boundary condition in MESA. Caplan et al. (2024) model Hawking stars that live out a normal-looking main sequence. A 2026 paper questions whether the Eddington limit really caps the accretion rate in that setup. Search used: "Hawking stars central black hole Eddington accretion luminosity main sequence Bellinger 2023".

Sources:
- [Caplan, Bellinger et al., arXiv:2312.07647](https://arxiv.org/html/2312.07647v1)
- [Bellinger et al., arXiv:2312.06782](https://arxiv.org/html/2312.06782v1)
- [Caplan et al., arXiv:2406.17052](https://arxiv.org/html/2406.17052v2)
- [Accretion of Primordial Black Holes in Stellar Interiors, arXiv:2606.02726](https://arxiv.org/pdf/2606.02726)
- [Hawking star (Wikipedia)](https://Www.Wikipedia.org/wiki/Hawking_star)
