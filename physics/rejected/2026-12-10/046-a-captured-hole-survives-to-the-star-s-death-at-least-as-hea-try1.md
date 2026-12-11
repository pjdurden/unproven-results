# A captured hole survives to the star's death, at least as heavy as its Eddington mass

- Hypothesis: #46 Some stars have black holes in their cores ([file](../../hypotheses/046-some-stars-have-black-holes-in-their-cores.md), [Lean](../../formal/H046.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [046-a-captured-hole-survives-to-the-star-s-death-at-least-as-hea-try1.lean](046-a-captured-hole-survives-to-the-star-s-death-at-least-as-hea-try1.lean)

## Result
Some star has a time t in its stellar phase, and a hole b, with all of the following:
- At t the star looks ordinary: its radius and luminosity are within the main sequence scatter for its mass.
- At t the star has an energy budget anomaly: the accretion power `Lacc b t` is positive and no larger than `L - Lnuc - Lgrav`. So the star shines more than its nuclear and thermal reservoirs supply.
- At the end of the stellar phase, b still sits inside the star's core.
- At the end of the stellar phase, b weighs at least the Eddington mass `kappa * Lacc b t / (4 pi G c)` of its earlier accretion power, and that mass is below the star's final mass.

So one snapshot of an ordinary-looking star with a luminosity excess sets lower bounds on two things at death: the mass of the black hole remnant and the mass of the star.

## How it follows from the hypothesis
1. The hypothesis gives a star s, a primordial hole b, a capture time tc in [onset, birth], and a time t in [birth, stop]. At t the star looks ordinary and `0 < Lacc b t`. Capture means b is in the core at every time in [tc, stop]. Both t and stop lie in that interval, so b is in the core at t and at stop.
2. Energy budget (`excess`): the energy balance writes L as `Lnuc + Lgrav` plus a sum of indicator terms. Every term is nonnegative, because efficiency and accretion rate are nonnegative and `c^2 >= 0`. The term for b equals `Lacc b t`, since b is in the core. So `Lacc b t <= L - Lnuc - Lgrav`.
3. Eddington bound at t: `Lacc b t <= 4 pi G c m_b(t) / kappa`. Rearranging gives `kappa Lacc/(4 pi G c) <= m_b(t)`.
4. The hole is primordial, so `formed b <= tEarly < onset < birth <= t`. That makes the hole's growth law hold on all of [t, stop]. Its derivative there is `(1 - eff) acc >= 0`, so m_b is monotone on [t, stop] (`hole_mono`) and `m_b(t) <= m_b(stop)`. The strict inequality `formed < t` is what makes m_b continuous at t, so this step uses the primordial origin.
5. At stop the hole is still in the core, so the hole-mass bound gives `m_b(stop) < M(stop)`. Chaining steps 3 to 5 gives the result.

## Why the hypothesis is needed
In the toy world `demoW 0`, the axioms all hold but the accretion strength is zero. Every hole then has `Lacc = 0`, so the condition `0 < Lacc b t` fails for every choice of s, t and b, and the Result is false there (`needs`).

```lean
def Result (w : World) : Prop :=
  ∃ (s : Fin w.D.nS) (t : ℝ) (b : Fin w.D.nH),
    t ∈ Set.Icc (w.D.birth s) (w.D.stop s) ∧
    w.D.OrdinaryLooking s t ∧
    w.D.InCore s b (w.D.stop s) ∧
    0 < w.D.Lacc b t ∧
    w.D.Lacc b t ≤ w.D.L s t - w.D.Lnuc s t - w.D.Lgrav s t ∧
    w.D.kappa * w.D.Lacc b t / (4 * Real.pi * w.D.G * w.D.c) ≤ w.D.m b (w.D.stop s) ∧
    w.D.kappa * w.D.Lacc b t / (4 * Real.pi * w.D.G * w.D.c) < w.D.M s (w.D.stop s)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The detailed bullet list matches `Result` term by term. The framing around it claims more than `Result` says:
  - **"A captured hole":** `Result` asks only for some hole `b` that is in the core at `stop`. It does not require `b` to be captured at birth or primordial.
  - **"Mass of the black hole remnant":** the formal model has no death, collapse or remnant. `Result` only bounds `m b (stop s)`, the mass of a hole that is still inside the star. Calling that a remnant is an extra physical claim.
  - **"Survives to the star's death":** this reads `stop` as death. The model only defines `stop` as the end of the stellar phase.

  A strict reading fails these, so the answer is NO.
- **FROM_WILD.** `Result` comes from chaining four modelling axioms, applied to the witness that the hypothesis supplies:
  - The `energy` axiom: the sum has nonnegative indicator terms, so `Lacc ≤ L − Lnuc − Lgrav`.
  - The `eddington` axiom: rearranged, it gives `κ·Lacc/(4πGc) ≤ m_b(t)`.
  - The `growth` axiom with `(1−eff)·acc ≥ 0`: `m_b` is monotone, so `m_b(t) ≤ m_b(stop)`.
  - The `m_lt` axiom: `m_b(stop) < M(stop)`.

  The hypothesis does only two jobs:
  - It supplies a star and an in-core hole with `Lacc > 0` at an ordinary-looking time.
  - Through "captured" and "primordial", it gives `InCore` at `t` and at `stop`, plus `formed < t`.

  So the wild content (capture of a primordial black hole at star birth) is used only to instantiate the witness. The "needs" check (`demoW 0`) only shows that `Result` needs `Lacc > 0`. It does not show that it needs capture or primordial origin: any hole that sits in the core from `t` to `stop` with positive accretion would do. The physics is the textbook Eddington-mass bound (`M ≥ κL/4πGc`) plus mass monotonicity under accretion. Nothing in it is specific to Hawking stars.
- **NOVELTY.** Using a luminosity excess to put an Eddington lower bound on a black hole's mass is standard. It is the usual way to estimate AGN and black hole masses. Bellinger, Caplan et al. (2023) model Hawking stars with Bondi-limited and Eddington-limited accretion regimes, and black holes in their models grow monotonically. Later papers (Caplan et al. 2024; arXiv 2606.02726) also treat Eddington-limited growth inside stars. Nothing in `Result` goes beyond these.
- **Search:** "Hawking stars primordial black hole Eddington limited accretion luminosity Bellinger Caplan 2023".
- **Verdict:** not worth keeping. It just repackages the axioms, and the wording of the claim overreaches.

Sources:
- [Solar evolution models with a central black hole (Bellinger, Caplan et al., arXiv:2312.06782)](https://arxiv.org/html/2312.06782v1)
- [Accretion of Primordial Black Holes in Stellar Interiors (arXiv:2606.02726)](https://arxiv.org/pdf/2606.02726)
- [The accretion, emission, mass and spin evolution of primordial black holes (arXiv:2312.14097)](https://arxiv.org/pdf/2312.14097)
- [Implications of primordial black holes on the first stars (arXiv:0812.0585)](https://arxiv.org/pdf/0812.0585)
