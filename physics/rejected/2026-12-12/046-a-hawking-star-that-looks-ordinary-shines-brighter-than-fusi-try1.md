# A Hawking star that looks ordinary shines brighter than fusion and contraction can explain, by less than nH Eddington luminosities of its own mass

- Hypothesis: #46 Some stars have black holes in their cores ([file](../../hypotheses/046-some-stars-have-black-holes-in-their-cores.md), [Lean](../../formal/H046.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [046-a-hawking-star-that-looks-ordinary-shines-brighter-than-fusi-try1.lean](046-a-hawking-star-that-looks-ordinary-shines-brighter-than-fusi-try1.lean)

## Result
In any World where the hypothesis holds, there is a star and a time during its stellar phase at which:
- the star sits on the main sequence within observational scatter, so its radius and luminosity both match a normal star of the same mass;
- its surface luminosity is strictly greater than its nuclear power plus the power released from its thermal and gravitational reservoir;
- that excess, L - Lnuc - Lgrav, is strictly less than nH · 4πGcM/κ. Here M is the star's current mass and nH is the number of holes in the population.

Put another way, the star looks normal in a colour-magnitude diagram but has a luminosity deficit, meaning light that its fusion and contraction cannot account for. The deficit is real but has a ceiling: it is set by the star's own Eddington luminosity, not by the mass of any hole.

## How it follows from the hypothesis
1. The hypothesis gives a star s, a primordial hole b, a capture time tc in [onset, birth] with b in the core on [tc, stop], and a time t in [birth, stop]. At t the star looks ordinary and 0 < Lacc(b,t).
2. Since tc ≤ birth ≤ t ≤ stop, the hole is in the core at t.
3. Each indicator term in the energy balance is nonnegative, because Lacc = eff·acc·c² ≥ 0. So the sum is at least its b-term, which equals Lacc(b,t) > 0. Energy balance then gives Lnuc + Lgrav < L.
4. For each hole i, its indicator term is below 4πGcM/κ. If i is in the core, Eddington bounds the term by 4πGc·m_i/κ, and m_i < M (a hole in a core is lighter than the star). If i is not in the core, the term is 0, and 0 < 4πGcM/κ.
5. The set of holes is nonempty because it contains b. So the sum is strictly below nH · 4πGcM/κ, and energy balance turns this into the upper bound on the excess.

## Why the hypothesis is needed
The model assumptions alone allow every star to be powered entirely by fusion and its thermal reservoir. In the toy world `demoW 0`, accretion is switched off and L = Lnuc + Lgrav = 1 at all times, so no star has a luminosity excess and Result fails. The excess comes only from a hole that has accreting matter, sits in the core, and belongs to a star that is still alive. That is exactly what the hypothesis supplies.

```lean
/-- Some ordinary-looking star outshines its nuclear plus thermal-gravitational power,
by less than `nH` Eddington luminosities of its own mass. -/
def Result (w : World) : Prop :=
  ∃ (s : Fin w.D.nS) (t : ℝ), t ∈ Set.Icc (w.D.birth s) (w.D.stop s) ∧
    w.D.OrdinaryLooking s t ∧
    w.D.Lnuc s t + w.D.Lgrav s t < w.D.L s t ∧
    w.D.L s t - w.D.Lnuc s t - w.D.Lgrav s t <
      (w.D.nH : ℝ) * (4 * Real.pi * w.D.G * w.D.c * w.D.M s t / w.D.kappa)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The math in the English summary follows Result, but the wording doesn't. Result is about an excess: L > Lnuc + Lgrav. The English calls this a "luminosity deficit", which says the opposite. The headline calls the star "a Hawking star", but Result says nothing about any hole, accretion, primordial origin or capture. The claim that the ceiling is "set by the star's own Eddington luminosity" is also misleading. The bound is nH times that luminosity, so it scales with how many holes exist in the whole population. With many holes the bound says almost nothing. Being strict, MATCH is NO.
- **FROM_WILD.** The wild parts of the hypothesis are never used: that the hole is primordial (formed ≤ tEarly), and that it was outside the core at onset and captured at birth. The proof only needs two facts. First, hole b is in the core at time t. Second, at that time 0 < Lacc(b,t) < L and the star looks ordinary. Given those, the `energy` axiom (L = Lnuc + Lgrav + the accretion power of holes in the core) turns Lacc > 0 straight into L > Lnuc + Lgrav. That is the hypothesis's own definition of accretion power, just rewritten. The upper bound comes only from the modelling axioms `eddington`, `m_lt`, `acc_nonneg` and `eff_nonneg` plus a sum over finitely many holes. So Result is a weakened restatement of "a star has an accreting hole in its core", passed through an energy-balance axiom. It is not a consequence of the wild claim. The `demoW 0` counterexample only shows that you need some accretion, not anything about primordial holes or capture at birth. The `Lacc < L` part of the hypothesis isn't even needed.
- **NOVELTY.** Bellinger et al. (2023) and Caplan et al. (2024) already model Hawking stars with an accretion luminosity added to fusion, capped by the Eddington or convective limit, and with radiative efficiency of about 0.08. The idea that accretion adds light which fusion doesn't explain, up to an Eddington-type limit, is how those models are built in the first place. It is not a new result.
- **Searches:** one search for "Hawking stars accretion luminosity Eddington limit central black hole Bellinger Caplan". It did not bring up the original Bellinger or Caplan papers; the evidence comes from a 2024 follow-up that cites both. The source arXiv:2312.07647 covers the same setup.
- **Verdict:** not worth keeping.

Sources:
- [Formation of Sub-Chandrasekhar Mass Black Holes and Red Stragglers via Hawking Stars (arXiv:2406.17052)](https://arxiv.org/pdf/2406.17052)
- [Eddington luminosity (Wikipedia)](https://en.wikipedia.org/wiki/Eddington_luminosity)
- [arXiv:2312.07647](https://arxiv.org/abs/2312.07647)
