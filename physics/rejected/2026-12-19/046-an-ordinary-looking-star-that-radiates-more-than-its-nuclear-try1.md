# An ordinary-looking star that radiates more than its nuclear and thermal power can supply

- Hypothesis: #46 Some stars have black holes in their cores ([file](../../hypotheses/046-some-stars-have-black-holes-in-their-cores.md), [Lean](../../formal/H046.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [046-an-ordinary-looking-star-that-radiates-more-than-its-nuclear-try1.lean](046-an-ordinary-looking-star-that-radiates-more-than-its-nuclear-try1.lean)

## Result

There is a star and a moment in its stellar phase where two things hold together. The star's surface radius and luminosity are within observational scatter of a main-sequence star of the same mass. Its surface luminosity is also strictly greater than nuclear burning plus release from the thermal and gravitational reservoir. So a star that passes the photometric test for "normal" still has an energy excess that standard stellar sources cannot explain. Stellar-population tests could look for exactly this signature.

## How it follows from the hypothesis

1. The hypothesis gives a star `s`, a primordial hole `b`, and a time `t` in `[birth s, stop s]`. At `t` the star looks ordinary and `0 < Lacc b t`.
2. Captured at birth means there is a capture time `tc ≤ birth s` after which the hole stays in the core until `stop s`. Since `tc ≤ birth s ≤ t ≤ stop s`, the hole is in the core at `t`.
3. Every hole's accretion power `eff * acc * c^2` is nonnegative, because `eff ≥ 0`, `acc ≥ 0` and `c^2 ≥ 0`. So every term of the indicator sum in the energy balance is nonnegative.
4. Because `b` is in the core at `t`, its indicator term equals `Lacc b t`. With step 3, the whole sum is at least that one term, which is positive.
5. Energy balance says `L = Lnuc + Lgrav + (sum)`. With step 4 this gives `Lnuc + Lgrav < L` at the same time `t` when the star looks ordinary.

## Why the hypothesis is needed

In the toy world `demoW 0` there is no accretion. At every time, `L = 1 = Lnuc + Lgrav`, so no star ever radiates more than its standard power sources. The Result fails there, even though every modelling assumption in `World` holds. The excess exists only because a hole sits in the core and accretes, and the wild claim is what supplies that hole.

```lean
/-- Some star, at some time in its stellar phase, looks like a main sequence star of its
mass while radiating strictly more than its nuclear and thermal-gravitational power. -/
def Result (w : World) : Prop :=
  ∃ (s : Fin w.D.nS) (t : ℝ), t ∈ Set.Icc (w.D.birth s) (w.D.stop s) ∧
    w.D.OrdinaryLooking s t ∧ w.D.Lnuc s t + w.D.Lgrav s t < w.D.L s t
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English says there is a star and a time in its stellar phase where it looks like a main-sequence star of its mass and its luminosity is strictly greater than Lnuc + Lgrav. That is exactly what `Result` says. The phrase "energy excess that standard stellar sources cannot explain" is fair, given that `Lnuc + Lgrav < L`. The line about stellar-population tests is commentary, not part of the claim.
- **FROM_WILD.** This is a restatement in different words, not a consequence of the wild claim.
  - The hypothesis already states both key facts directly: the star looks ordinary at time t, and `0 < Lacc b t`.
  - The `energy` axiom in `World` builds the hole's accretion power into L by definition: L = Lnuc + Lgrav + (accretion from holes in the core). So "L > Lnuc + Lgrav" just means "some hole in the core is accreting".
  - The parts that make the claim wild do almost no work:
    - `Primordial b` is never used.
    - `Lacc b t < L s t` is never used.
    - `CapturedAtBirth` is used only to show the hole is in the core at t.
  - Replace "primordial hole captured at birth" with "any hole in the core at t" and the proof goes through unchanged.
  - The `demoW 0` argument only shows that some assumption is needed, not that the wild one is. With no accreting hole there is no extra power term, which is true by construction.
  - What's left is "an accreting hole in an ordinary-looking star adds luminosity". That is an accounting identity built into the model, not a consequence of the hypothesis.
- **NOVELTY.**
  - Bellinger et al. 2023 (the source paper) model solar-type stars with a central primordial black hole whose accretion supplies part of the luminosity. That is the whole point of "Hawking stars".
  - The follow-up paper on ultra-faint dwarf galaxies says some of these stars live out their entire main-sequence life before the hole comes to dominate. So an ordinary-looking star with extra accretion power is already the published picture.
  - No source I found says outright that such a star is observationally indistinguishable from a normal one. But the Result adds nothing beyond the setup of those papers.
  - Search used: "Hawking stars central black hole accretion luminosity main sequence indistinguishable Bellinger 2023".
  - Sources:
    - [arXiv:2312.07647](https://arxiv.org/abs/2312.07647v2) ([html](https://arxiv.org/html/2312.07647v1))
    - [Springer Ap&SS version](https://link.springer.com/article/10.1007/s10509-024-04270-1)
    - [arXiv:2406.17052](https://arxiv.org/html/2406.17052v2)
    - [arXiv:2312.06782](https://arxiv.org/html/2312.06782v1)
- **Verdict:** not worth keeping. It restates what the hypothesis already assumes, and the primordial and captured-at-birth parts are decoration.
