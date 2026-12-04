# An ordinary-looking star whose nuclear and thermal power fall short of its luminosity, with the shortfall setting a minimum black hole mass in its core

- Hypothesis: #46 Some stars have black holes in their cores ([file](../../hypotheses/046-some-stars-have-black-holes-in-their-cores.md), [Lean](../../formal/H046.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [046-an-ordinary-looking-star-whose-nuclear-and-thermal-power-fal-try3.lean](046-an-ordinary-looking-star-whose-nuclear-and-thermal-power-fal-try3.lean)

## Result
If the hypothesis holds, there is a star and a time in its stellar phase with these properties:
1. Its radius and luminosity are within the observational scatter of a main sequence star of the same mass.
2. Its surface luminosity is strictly larger than its nuclear power plus the power released from its thermal and gravitational reservoir. This gap is measurable in principle, for example as a neutrino deficit.
3. The gap sets a lower bound on the total mass of black holes in the core: κ·(L − L_nuc − L_grav) ≤ 4πGc·(core hole mass).

The star sits in a normal place on the HR diagram. Its internal energy budget does not balance, and the size of the gap gives a minimum for the mass hidden in its core.

## How it follows from the hypothesis
1. The hypothesis gives a star s and a hole b. The hole was captured at a time tc ≤ birth(s) and stays in the core until stop(s). It also gives a time t in [birth, stop] at which the star looks ordinary and L_acc(b,t) > 0.
2. Since tc ≤ birth ≤ t ≤ stop, the hole b is in the core at time t.
3. Every accretion luminosity is non-negative, because efficiency, accretion rate and c² are all non-negative. So the sum of L_acc over the holes in the core is at least the term for b, and that term is positive.
4. Energy balance says this sum equals L − L_nuc − L_grav. So the deficit is positive.
5. Take each hole in the core. Its Eddington limit L_acc ≤ 4πGc·m/κ gives κ·L_acc ≤ 4πGc·m once both sides are multiplied by κ > 0. A hole outside the core adds 0 to both sides. Summing over all holes gives κ·(deficit) ≤ 4πGc·(core hole mass).

## Why the hypothesis is needed
In the toy world `demoW 0` the hole does not accrete. Energy balance then forces L = L_nuc + L_grav at every time in the stellar phase. No star ever has a positive deficit, so the Result fails. The Result depends on a hole that is captured, stays in the core and accretes while the star still looks ordinary. That accretion is what makes the nuclear and thermal budget fail to balance while the surface looks normal.

```lean
/-- Surface luminosity not supplied by nuclear burning or by the thermal and gravitational reservoir. -/
def lumDeficit (D : StellarData) (s : Fin D.nS) (t : ℝ) : ℝ :=
  D.L s t - D.Lnuc s t - D.Lgrav s t

/-- Total mass of the holes lying in the core of star `s` at time `t`. -/
def coreHoleMass (D : StellarData) (s : Fin D.nS) (t : ℝ) : ℝ :=
  ∑ b, Set.indicator {b | D.InCore s b t} (fun b => D.m b t) b

/-- Some star, at some time in its stellar phase, looks like a main sequence star of its
mass, yet radiates strictly more than its nuclear and thermal sources supply; and the
deficit bounds the black hole mass hidden in its core from below:
`coreHoleMass ≥ kappa * deficit / (4 π G c)`. -/
def Result (w : World) : Prop :=
  ∃ (s : Fin w.D.nS) (t : ℝ), t ∈ Set.Icc (w.D.birth s) (w.D.stop s) ∧
    w.D.OrdinaryLooking s t ∧ 0 < lumDeficit w.D s t ∧
    w.D.kappa * lumDeficit w.D s t ≤
      4 * Real.pi * w.D.G * w.D.c * coreHoleMass w.D s t
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** Numbered items 1–3 match `Result`. The rest of the English says more than the Lean does.
  - "Measurable in principle, for example as a neutrino deficit" is a physics claim the Lean never states.
  - "Its internal energy budget does not balance" contradicts the model. The `energy` axiom says the budget balances exactly. What the code calls `lumDeficit` is just the accretion term written under another name. The English presents a bookkeeping relabel as an observable anomaly. Because the English adds claims and misreads what "deficit" means here, the answer is NO.
- **FROM_WILD.** The Result follows from two modelling axioms: `energy` (the deficit equals the sum of accretion power from holes in the core) and `eddington` (multiply each term by κ and add them up). It also needs one fact: some hole is in the core at a time t when the star looks ordinary and accretion power is positive.
  - The wild parts are `Primordial`, and the claim in `CapturedAtBirth` that the hole was outside the core at onset and entered it by birth. Neither is used except to extract `InCore s b t`.
  - A non-primordial hole that wandered into a core at any time would give the same Result. So the hypothesis is used in a decorative, instantiated way, and the Result is a restatement of it through the axioms.
  - `notAlways` only shows that you need *some* accreting hole in a core. It does not show you need the primordial or capture-at-birth story.
- **NOVELTY.** The bound κL_acc ≤ 4πGc·M_BH, which turns a luminosity into a minimum black hole mass, is the textbook Eddington-mass argument used routinely for AGN and quasars. Eddington-limited accretion onto a black hole in a star's core is the standard setup in the Hawking-star literature (Bellinger, Caplan et al. 2023, arXiv:2312.07647, cited in the hypothesis). The pieces are known; the only thing new is that they are combined trivially. My one web search turned up nothing specific to this combination; the KNOWN verdict rests on the Eddington bound being standard.
- **Verdict:** not worth keeping. It is a restatement of the axioms, the wild premise isn't used, and the English oversells it.

Sources:
- [arXiv:2312.07647](https://arxiv.org/abs/2312.07647)
- [Primordial Black Holes, Hawking Radiation and the Early Universe](https://arxiv.org/pdf/hep-ph/0503267)
- [The Primordial Black Hole Mass Range](https://arxiv.org/pdf/1511.08801)
