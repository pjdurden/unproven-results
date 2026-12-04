# An ordinary-looking star whose luminosity exceeds its nuclear plus thermal power

- Hypothesis: #46 Some stars have black holes in their cores ([file](../../hypotheses/046-some-stars-have-black-holes-in-their-cores.md), [Lean](../../formal/H046.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [046-an-ordinary-looking-star-whose-luminosity-exceeds-its-nuclea-try1.lean](046-an-ordinary-looking-star-whose-luminosity-exceeds-its-nuclea-try1.lean)

## Result
At some moment in its life, some star looks like an ordinary main-sequence star of its mass, in both radius and luminosity. At that same moment it radiates strictly more than its nuclear burning and its thermal and gravitational reservoir supply together:

L(s,t) > Lnuc(s,t) + Lgrav(s,t).

This gives a test that surface observations alone cannot settle. Photometry and spectroscopy show nothing unusual, but the star's energy budget does not close. A measurement of the nuclear rate (for example from neutrinos) together with the thermal rate would show the shortfall.

## How it follows from the hypothesis
1. The hypothesis gives a star `s`, a primordial hole `b` captured at birth, and a time `t` in the star's life. At `t` the star looks ordinary and `0 < Lacc b t`.
2. Capture at birth gives a time `tc ≤ birth s` such that `b` stays in the core for all times from `tc` to `stop s`. Since `tc ≤ birth s ≤ t ≤ stop s`, `b` is in the core at `t`.
3. Every accretion power is nonnegative, because the efficiency, the accretion rate and `c²` are all nonnegative. So every term of the indicator sum in the energy balance is nonnegative.
4. Since `b` is in the core at `t`, its term in that sum equals `Lacc b t`. With step 3, the whole sum is at least `Lacc b t`, which is greater than 0.
5. The energy balance says `L = Lnuc + Lgrav + sum`. Therefore `L > Lnuc + Lgrav` at `t`, and the star looks ordinary at that same `t`.

## Why the hypothesis is needed
The modelling assumptions in `World` allow every hole to accrete nothing. In the toy world `demoW 0`, the star looks ordinary (R = Rms, and L = 1 is within the tolerance of Lms = 2). However, its luminosity equals exactly Lnuc + Lgrav = 1 + 0 at every time, so no star in that world has a shortfall. The hypothesis is what forces a captured hole to be accreting at a moment when the star looks ordinary. That accretion opens the gap between the luminosity and the star's internal power sources.

```lean
/-- Some star, at some moment of its life, looks like an ordinary main sequence star while
radiating strictly more than its nuclear and thermal-gravitational power together. -/
def Result (w : World) : Prop :=
  ∃ (s : Fin w.D.nS) (t : ℝ), t ∈ Set.Icc (w.D.birth s) (w.D.stop s) ∧
    w.D.OrdinaryLooking s t ∧ w.D.Lnuc s t + w.D.Lgrav s t < w.D.L s t
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim agrees with `Result`: there is some star `s` and time `t` in its life where the star looks ordinary (R and L each within `tol` of the main-sequence values) and `Lnuc + Lgrav < L`. The extra text about neutrinos and the energy budget not closing is commentary, not part of the formal claim. One small overreach: "looks like an ordinary main-sequence star" really means "within a tolerance of up to 100%". The demo uses 50% and accepts L = 2 against Lms = 2, and would accept L = 1. That is loose, but `Result` says the same thing, so the claim still matches.
- **FROM_WILD.** `Result` is the hypothesis restated through a modelling assumption. It does not follow from the wild part.
  - The `energy` axiom in `World` *defines* L − Lnuc − Lgrav as the sum of accretion power from holes in the core. So `Result` is just "some ordinary-looking star has positive accretion power from an in-core hole at some moment".
  - The wild content is that the hole is primordial and was captured at birth. Neither matters. `Primordial b` is never used. `CapturedAtBirth` is used only to get `InCore s b t`.
  - A hole that formed late, or was captured in the middle of the star's life, gives the same `Result`. So does any non-nuclear, non-thermal term you add to the energy balance.
  - The "shortfall" is the hole's accretion term under another name. The step "an ordinary-looking star has an energy-budget gap" comes from the energy axiom, not from the physics of Hawking stars.
  - The `demoW 0` argument only shows that accretion has to be nonzero. It does not show that the hypothesis is doing real work.
- **NOVELTY.** The idea that a star partly powered by accretion onto a central black hole has luminosity beyond its nuclear output, and that neutrinos would show it, is old. Clayton et al. (1975) proposed that about two-thirds of the Sun's luminosity could come from accretion onto a central black hole, to explain the solar neutrino deficit. The Hawking-star papers (Bellinger et al. 2023; Caplan, Bellinger and Santarelli, arXiv:2312.07647) model exactly this: an accretion term in the star's energy budget while it looks ordinary.
- **Search run:** "Hawking stars black hole accretion luminosity solar neutrino flux main sequence Bellinger 2023".

Sources:
- [arXiv:2312.07647 (html)](https://arxiv.org/html/2312.07647v1)
- [ar5iv 2312.07647](https://ar5iv.labs.arxiv.org/html/2312.07647)
- [arXiv:2312.07647 pdf](https://arxiv.org/pdf/2312.07647v1)

**Verdict:** don't keep it. The result is a restatement of the energy axiom, and the physics is from 1975.
