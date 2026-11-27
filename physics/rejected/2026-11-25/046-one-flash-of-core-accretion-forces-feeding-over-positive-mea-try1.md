# One flash of core accretion forces feeding over positive measure, irreversible gas loss, and lifelong floors on stellar mass and core size

- Hypothesis: #46 Some stars have black holes in their cores ([file](../../hypotheses/046-some-stars-have-black-holes-in-their-cores.md), [Lean](../../formal/H046.lean))
- Date: 2026-11-25
- Status: REJECTED
- Lean: [046-one-flash-of-core-accretion-forces-feeding-over-positive-mea-try1.lean](046-one-flash-of-core-accretion-forces-feeding-over-positive-mea-try1.lean)

## Result
There are a star, a hole older than every star, and a time t in the star's life at which the hole's accretion power Lacc(t) is positive, such that all of the following hold.

- **Not a flash.** The times in the stellar phase at which the hole sits in the core and swallows matter have positive Lebesgue measure.
- **Irreversible loss.** The star's mass outside the hole, M - m, is strictly smaller at the end than at birth, but still positive.
- **Permanent floors.** At every later time until the end of the stellar phase, the total mass exceeds kappa Lacc(t) / (4 pi G c), and the core radius exceeds kappa Lacc(t) / (2 pi c^3). The second floor does not contain G.
- **Ordinary looks cap the light.** At time t the radius floor lies below (1 + tol) Rms(M(t)). Hence Lacc(t) < 2 pi c^3 (1 + tol) Rms(M(t)) / kappa, a cap set by the main sequence alone.

The hypothesis supplies accretion light at a single instant, with no continuity, measurability or integrability of the accretion rate. The conclusions concern the whole life of the star.

## How it follows from the hypothesis
1. The hole is primordial, so it formed before every stellar onset. Its growth law therefore holds at every time of the stellar phase, including birth itself.
2. Capture at birth keeps the hole in the core throughout the phase.
3. Positive accretion light at t forces a positive infall rate there. Since efficiency is below one, dm/dt > 0 at t.
4. The mass m is nondecreasing. If m(birth) = m(stop), then m would be constant on the closed interval and its derivative within the interval at t would vanish, contradicting step 3. This also covers t at an endpoint. So m(birth) < m(stop).
5. If the feeding times had measure zero, dm/dt would vanish almost everywhere. It would then be integrable with integral zero, and the fundamental theorem of calculus for everywhere differentiable functions would give m(birth) = m(stop), contradicting step 4.
6. Total mass never rises and m strictly rises overall, so M - m strictly falls. It stays positive because a core hole is lighter than its star.
7. The Eddington limit at t gives kappa Lacc(t) / (4 pi G c) <= m(t). Monotonicity carries this to all later times. The bound m < M gives the mass floor, and containment of the horizon in the core gives the radius floor.
8. At t the core lies inside the star, whose radius is at most (1 + tol) Rms(M(t)) because it looks ordinary. This gives the last claim.

## Why the hypothesis is needed
In the toy world with accretion strength zero, every modelling assumption holds, but no hole ever emits accretion light or swallows matter. The result fails there.

```lean
/-- Smallest mass whose Eddington limit allows the accretion power of the hole at time t. -/
def floorMass (D : StellarData) (b : Fin D.nH) (t : ℝ) : ℝ :=
  D.kappa * D.Lacc b t / (4 * Real.pi * D.G * D.c)

/-- Horizon radius belonging to that smallest mass. -/
def floorRadius (D : StellarData) (b : Fin D.nH) (t : ℝ) : ℝ :=
  D.kappa * D.Lacc b t / (2 * Real.pi * D.c ^ 3)

/-- Times in the stellar phase at which the hole is in the core and swallows matter. -/
def feeding (D : StellarData) (s : Fin D.nS) (b : Fin D.nH) : Set ℝ :=
  {x | x ∈ Set.Ioo (D.birth s) (D.stop s) ∧ D.InCore s b x ∧ 0 < D.acc b x}

def Result (w : World) : Prop :=
  ∃ (s : Fin w.D.nS) (b : Fin w.D.nH) (t : ℝ),
    t ∈ Set.Icc (w.D.birth s) (w.D.stop s) ∧
    (∀ s', w.D.formed b < w.D.onset s') ∧
    0 < w.D.Lacc b t ∧
    0 < MeasureTheory.volume (feeding w.D s b) ∧
    w.D.M s (w.D.stop s) - w.D.m b (w.D.stop s)
      < w.D.M s (w.D.birth s) - w.D.m b (w.D.birth s) ∧
    0 < w.D.M s (w.D.stop s) - w.D.m b (w.D.stop s) ∧
    (∀ x ∈ Set.Icc t (w.D.stop s),
      floorMass w.D b t < w.D.M s x ∧ floorRadius w.D b t < w.D.coreR s x) ∧
    floorRadius w.D b t < (1 + w.D.tol) * w.D.Rms (w.D.M s t)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: NOT FOUND

NOTES:

**MATCH.** The bullets in the body agree with Result, and the cap on Lacc follows from the last conjunct because kappa, c > 0. The headline and some framing claim more:
- "Lifelong floors": Result gives the floors only on [t, stop]. Since t may be late, even equal to stop, they can reduce to a single instant.
- "One flash … forces": Result is a bare existential. It does not say that every hole with a flash has these consequences. Nor does it place the hole in the core at t, only in the core and feeding somewhere on a set of positive measure.
- "Irreversible gas loss": Result states only an endpoint inequality, M−m at stop < M−m at birth. Also, M includes any other holes in the core, so M−m is not gas. If another hole sits in the core, the gas reading is unsupported.

**FROM_WILD.** The hypothesis is needed logically, since the a = 0 world fails Result. It is used only to supply an instance for the modelling assumptions:
- Restated conjuncts: t in the stellar phase and Lacc(t) > 0 are copied. "Older than every star" is Primordial plus the `early` axiom.
- Floors: these are the `eddington`, `m_lt` and horizon-in-core axioms at one hole, plus monotone m from `growth`. They hold for any in-core hole of any origin. The G cancellation is M = L·kappa/(4πGc) put into 2GM/c².
- Radius cap: `core_lt` plus the radius half of OrdinaryLooking. The luminosity half, and Lacc < L, are not used in the argument.
- M−m: `M_anti` plus `growth`. Positivity is just `m_lt`.
- Positive-measure feeding: this is the only non-trivial step. It is the calculus fact that a nondecreasing, everywhere differentiable function with positive derivative at one point cannot have derivative zero almost everywhere. It comes from the imposed differentiable growth law, not from stellar physics.
- Primordial origin only ensures the hole exists before birth. Capture only keeps it in the core. Any preexisting hole that stays in the core would do.

I did consider the contrary case. "Feeding in the core on positive measure" cannot occur without a hole in a star, so the dependence is more than vacuous. It is still borderline at best, and the instruction is to answer NO when unsure.

**Physics weakness.** The floors rest on a strict Eddington cap. According to search summaries (I did not read the full papers), recent work disputes that cap:
- arXiv 2606.02726: the cap does not constrain accretion in an optically thin regime.
- arXiv 2606.02700: photon trapping limits the escaping luminosity but gives no Eddington cap on accretion in spherical geometry.
- arXiv 1906.05950: the cap limits radiation-carried luminosity, so it may not limit growth under convection.

The formal assumption concerns Lacc rather than the infall rate, so only the first and third objections bear on it fairly directly.

**NOVELTY.** I ran two searches: (1) Hawking star / primordial hole, Eddington lower bound on hole mass and growth; (2) G-free cap 2πc³R/κ from the Eddington limit plus the horizon radius. I also fetched the abstract page of the source paper. I found no statement of this exact package or of the G-free core-radius floor. The ingredients are standard: L_E = 4πcGM/κ for a star's central hole is reported in 2312.06782, and growth consuming the star is also covered there. The floor is one line of algebra from these, so NOT FOUND does not mean significant.

Sources:
- [2312.07647](https://arxiv.org/abs/2312.07647)
- [2312.06782](https://arxiv.org/pdf/2312.06782)
- [2606.02726](https://arxiv.org/pdf/2606.02726)
- [2606.02700](https://arxiv.org/pdf/2606.02700)
- [1906.05950](https://arxiv.org/pdf/1906.05950)
- [0901.1093](https://arxiv.org/pdf/0901.1093)
- [0812.0585](https://arxiv.org/pdf/0812.0585)
- [Eddington luminosity](https://en.wikipedia.org/wiki/Eddington_luminosity)
