# The light from accretion in an ordinary-looking star sets a minimum depth for its captured hole inside the core at the star's death

- Hypothesis: #46 Some stars have black holes in their cores ([file](../../hypotheses/046-some-stars-have-black-holes-in-their-cores.md), [Lean](../../formal/H046.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [046-the-light-from-accretion-in-an-ordinary-looking-star-sets-a-try2.lean](046-the-light-from-accretion-in-an-ordinary-looking-star-sets-a-try2.lean)

## Result
There is a star, a black hole and a time t in the star's life with these properties. At t the star looks like an ordinary main sequence star. It shines more than its nuclear and thermal-gravitational power can account for. Accretion onto the hole radiates a positive power Lacc(t).

Define the hole's depth inside the core as depth = coreR − (distance from the hole to the centre). Then:

1. The hole is deeper inside the core at the end of the stellar phase than it was when the cloud began to collapse: depth(onset) < depth(stop).
2. The accretion power seen at any time t during the life sets a minimum for the depth at death: κ·Lacc(t) < 2π c³ · depth(stop).

The second bound does not contain G. Light emitted while the star is alive fixes, in absolute terms, how far inside the core the hole must sit when the star dies.

## How it follows from the hypothesis
1. Primordial gives formed ≤ tEarly, and tEarly < onset < birth < stop. So the growth law dm/dt = (1−eff)·acc ≥ 0 holds at every time from the onset of collapse to the end of the stellar phase. By the monotonicity theorem for nonnegative derivatives, m is nondecreasing there (`m_mono`, `m_le`).
2. Capture at birth gives a time tc ≤ birth after which the hole stays in the core until stop. So the hole is in the core both at t and at stop.
3. At the end of the stellar phase, the in-core condition sep + 2Gm/c² < coreR gives (2G/c²)·m(stop) < depth(stop).
4. The hole existed at onset (step 1) but was not in the core then. So depth(onset) ≤ 2G·m(onset)/c². Since m(onset) ≤ m(stop) (step 1), step 3 gives depth(onset) < depth(stop).
5. The Eddington limit at t gives κ·Lacc(t) ≤ 4πGc·m(t). Growth gives m(t) ≤ m(stop). Also 4πGc·m(stop) = 2πc³·(2G/c²)·m(stop), which by step 3 is less than 2πc³·depth(stop). The factor G cancels.
6. Energy balance at t: L − Lnuc − Lgrav equals the sum of the accretion powers of the holes in the core. Every term is nonnegative, and the term for our hole is Lacc(t) > 0. So Lnuc + Lgrav < L.

## Why the hypothesis is needed
In the world `demoW 0`, a primordial hole is captured at the birth of an ordinary-looking star and stays in its core. Every modelling axiom holds, but nothing accretes. Result asks for positive accretion power, so it fails there.

The hypothesis supplies two things that are both needed:
- **Positive accretion while the star looks ordinary.** This drives the energy excess in step 6 and the size of the bound in step 5.
- **A primordial hole captured at birth.** The hole must already exist when collapse begins (so the growth law covers the whole period from onset to death) and must stay in the core until the end. Steps 3 to 5 rest on this.

```lean
/-- How far inside the core boundary the hole sits: core radius minus distance to the centre. -/
def depth (w : World) (s : Fin w.D.nS) (b : Fin w.D.nH) (t : ℝ) : ℝ :=
  w.D.coreR s t - sep (w.D.pos b t) (w.D.centre s t)

/-- Some ordinary-looking star outshines fusion plus contraction at a time t, and the
accretion power at t forces a hole to sit deeper in the core at death than at the onset of
collapse, by a depth at least kappa * Lacc / (2 pi c^3). -/
def Result (w : World) : Prop :=
  ∃ (s : Fin w.D.nS) (b : Fin w.D.nH) (t : ℝ), t ∈ Set.Icc (w.D.birth s) (w.D.stop s) ∧
    w.D.OrdinaryLooking s t ∧
    w.D.Lnuc s t + w.D.Lgrav s t < w.D.L s t ∧
    0 < w.D.Lacc b t ∧
    depth w s b (w.D.onset s) < depth w s b (w.D.stop s) ∧
    w.D.kappa * w.D.Lacc b t < 2 * Real.pi * w.D.c ^ 3 * depth w s b (w.D.stop s)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH fails.** Result is purely existential: there is some star s, some hole b and some time t for which the bound κ·Lacc(t) < 2πc³·depth(stop) holds. The English point 2 says "the accretion power seen at **any** time t during the life sets a minimum for the depth at death." It also says light emitted while the star lives "fixes how far inside the core the hole must sit." Both read as a universal law, but Result proves the bound only at the one time t it picks.
- **FROM_WILD fails.** Once you assume an in-core hole that accretes, everything follows from the modelling axioms by short algebra.
  - Bound (2): the Eddington axiom gives κ·Lacc ≤ 4πGc·m. That equals 2πc³·r_s, where r_s = 2Gm/c² is the horizon radius. The InCore definition at stop says r_s < depth. Growth makes m(t) ≤ m(stop). G cancels only because both L_Edd and r_s are proportional to Gm, which is a textbook identity, not a finding.
  - Inequality (1): depth(onset) < depth(stop) comes straight from how CapturedAtBirth and InCore are defined. The hole is "not in core" at onset, so depth(onset) ≤ r_s(onset). It is "in core" at stop, so r_s(stop) < depth(stop), and mass only grows. This is about definitions, not physics.
  - The energy excess Lnuc + Lgrav < L is just the energy-balance axiom plus Lacc > 0.
  - The wild parts of the hypothesis are used only in trivial ways. "Primordial" only guarantees the hole exists at onset so the growth law applies; any hole formed before onset would do. "Captured at birth" only supplies InCore at stop and ¬InCore at onset. The physical claim (a sunlike star powered by a hole while looking normal) does no real work. The `demoW 0` counterexample just shows that Lacc > 0 is needed, which is trivial.
  - The result is also physically empty. A core depth greater than the Schwarzschild radius of a sub-stellar hole is an absurdly weak bound: it amounts to kilometres versus the core radius.
- **NOVELTY: known.** L_Edd = 4πGMc/κ = 2πc³R_s/κ follows from the standard Eddington luminosity with R_s = 2GM/c² substituted in. The search didn't find a source written in exactly the R_s form; that substitution is one line of algebra. Sources: [Wikipedia: Eddington luminosity](https://en.wikipedia.org/wiki/Eddington_luminosity), [Mandel, back-of-the-envelope notes on Eddington](https://ilyamandel.github.io/BackOfTheEnvelopeNotes/Eddington.pdf), [Princeton radiative transfer notes](https://www.astro.princeton.edu/~burrows/classes/403/transfer.pdf). The hypothesis comes from [arXiv:2312.07647](https://arxiv.org/abs/2312.07647).
- **Verdict:** not worth keeping.
