# A star with a captured hole shows a luminosity excess over nuclear and thermal power, capped by its own Eddington limit

- Hypothesis: #46 Some stars have black holes in their cores ([file](../../hypotheses/046-some-stars-have-black-holes-in-their-cores.md), [Lean](../../formal/H046.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [046-a-star-with-a-captured-hole-shows-a-luminosity-excess-over-n-try1.lean](046-a-star-with-a-captured-hole-shows-a-luminosity-excess-over-n-try1.lean)

## Result
In any world where the hypothesis holds, there is a star and a moment in its life where three things are true:

1. The star looks like an ordinary main sequence star.
2. Its surface luminosity is strictly larger than its nuclear power plus the power drawn from its thermal and gravitational reservoir. So there is a positive, measurable energy excess `L - Lnuc - Lgrav`.
3. That excess is at most `nH · (4πGc/κ) · M`. This is the Eddington luminosity of the star's whole mass, multiplied by the number of holes in the population.

Put observationally, an ordinary-looking star carries a hidden engine. An energy budget, for example neutrino-inferred nuclear power set against photon luminosity, would reveal it. The size of the excess is bounded by the star's own mass.

## How it follows from the hypothesis
1. The hypothesis supplies a star `s`, a primordial hole `b`, a capture time `tc ≤ birth s` with the hole in the core on `[tc, stop s]`, and a time `t` in the stellar phase. At `t` the star looks ordinary and `0 < Lacc b t`.
2. Since `tc ≤ birth s ≤ t ≤ stop s`, the hole is in the core at `t`.
3. Each accretion power `eff · acc · c²` is nonnegative. So every term of the indicator sum in the energy balance is nonnegative.
4. The term for `b` equals `Lacc b t > 0`, so the sum is at least `Lacc b t`. The energy balance then gives `L - Lnuc - Lgrav > 0`.
5. For the upper bound, take each hole `b'`:
   - If it is in the core, the Eddington bound and `m < M` give `Lacc ≤ (4πGc/κ) m < (4πGc/κ) M`.
   - If it is not in the core, the term is `0`, which is below `(4πGc/κ) M` because `M > 0`.
6. Summing over the `nH` holes bounds the excess by `nH · (4πGc/κ) · M`.

## Why the hypothesis is needed
Take the toy world `demoW 0`. Its hole sits in the core of the star but does not accrete. All the modelling axioms hold there, yet `L = 1 = Lnuc + Lgrav` at every time. So no star has a positive luminosity excess, and the Result fails. The positive accretion power on a captured hole, which is the wild content, is exactly what produces the excess.

```lean
def Result (w : World) : Prop :=
  ∃ (s : Fin w.D.nS) (t : ℝ), t ∈ Set.Icc (w.D.birth s) (w.D.stop s) ∧
    w.D.OrdinaryLooking s t ∧
    0 < w.D.L s t - w.D.Lnuc s t - w.D.Lgrav s t ∧
    w.D.L s t - w.D.Lnuc s t - w.D.Lgrav s t ≤
      (w.D.nH : ℝ) * (4 * Real.pi * w.D.G * w.D.c / w.D.kappa * w.D.M s t)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The title says the excess is "capped by its own Eddington limit." Result says something weaker: the excess is at most nH · (4πGc/κ) · M, the star's whole-mass Eddington luminosity times the number of holes in the entire population. Body point 3 states this correctly, but the title and the "bounded by the star's own mass" line claim more than Result. The observational gloss about neutrino-inferred nuclear power set against photon luminosity is also not in Result. Being strict, the English overclaims.
- **FROM_WILD.** The excess L − Lnuc − Lgrav is, by the `energy` axiom, exactly the sum of accretion powers from holes in the core. So "positive excess" just restates the hypothesis's "0 < Lacc b t" for a hole in the core at time t. The rest of the wild content is decorative:
  - `Primordial` is never used. Any hole in the core gives the same result.
  - `CapturedAtBirth` is used only to show the hole is in the core at t.
  - The upper bound comes entirely from the modelling axioms (`eddington`, `m_lt`, `M_pos`, nonnegative eff and acc) and needs nothing from the hypothesis.
  - The `demoW 0` argument only shows that some accretion is needed, not that the wild claim is. What remains is: if a star has an accreting hole inside it, its energy budget includes that hole's accretion power, and the Eddington limit caps it. That is a special case built into the axioms, not something earned from the hypothesis.
- **NOVELTY.** Hawking (1971) already proposed that a central primordial black hole's accretion supplies part of the Sun's luminosity. Bellinger, Caplan et al. (2023) model exactly this split: accretion power alongside nuclear power, with radiative efficiency and Eddington/Bondi-type limits. Their follow-ups study when the hole's luminosity takes over. A luminosity excess capped by Eddington is standard in this literature. Search: "Hawking stars primordial black hole stellar core accretion luminosity Eddington limit Bellinger Caplan". That search did not turn up an explicit Eddington cap in these papers; I'm relying on my own knowledge of them for that point.
- **Verdict:** not worth keeping.

Sources:
- [arXiv:2312.07647 (Caplan, Bellinger et al.)](https://arxiv.org/abs/2312.07647v2)
- [arXiv:2312.06782, Solar evolution models with a central black hole](https://arxiv.org/html/2312.06782v1)
- [arXiv:2406.17052, Sub-Chandrasekhar BHs via Hawking stars](https://arxiv.org/html/2406.17052v2)
- [ar5iv 2312.07647](https://ar5iv.labs.arxiv.org/html/2312.07647)
