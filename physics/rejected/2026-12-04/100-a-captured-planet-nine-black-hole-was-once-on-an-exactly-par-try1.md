# A captured Planet Nine black hole was once on an exactly parabolic orbit and is under 40 G M_E / c^2 in radius

- Hypothesis: #100 Planet Nine is a primordial black hole ([file](../../hypotheses/100-planet-nine-is-a-primordial-black-hole.md), [Lean](../../formal/H100.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [100-a-captured-planet-nine-black-hole-was-once-on-an-exactly-par-try1.lean](100-a-captured-planet-nine-black-hole-was-once-on-an-exactly-par-try1.lean)

## Result
Assume the hypothesis holds. Then some unseen body in the Solar System meets two conditions:
1. At some moment between the Sun's birth and now, its two-body heliocentric orbital energy was exactly zero. In other words, it was once on an exactly parabolic orbit, on the line between escaping and being bound.
2. All of its mass lies inside a radius of at most 40 G M_E / c^2. That is about 18 cm, so the body is smaller than a football.

## How it follows from the hypothesis
1. The hypothesis gives a body `j` that is a black hole (`radius j ≤ 2 G m_j / c^2`), has a few Earth masses (`m_j ≤ 20 M_E`), and was captured. Capture means there are times `s < tc` in `[sunBirth, now]` with positive energy at `s` and negative energy at `tc`.
2. Newton's law holds for the actual bodies on `[sunBirth, now]`. So at every time in that interval, the position and velocity of `j` are differentiable and therefore continuous.
3. The body never sits on an occupied place, and the Sun's place `0` is always occupied. So its heliocentric distance is never zero. This makes the energy `|v|^2/2 - μ/|x|` continuous on `[s, tc]`.
4. By the intermediate value theorem, the energy goes from positive at `s` to negative at `tc`, so it equals zero at some time `t` in `[s, tc]`. That `t` lies in `[sunBirth, now]`.
5. From the black hole condition and the mass cap: `radius ≤ 2 G m / c^2 ≤ 2 G (20 M_E) / c^2 = 40 G M_E / c^2`. This uses `G > 0` and `c^2 > 0`.

## Why the hypothesis is needed
The Result requires an unseen body to exist. The World `eW`, which has no unseen bodies, is valid, and the Result fails there. Without capture, nothing forces a zero-energy crossing: a body could have been bound the whole time. Without the black hole condition and the mass range, nothing limits the radius.

```lean
/-- Some unseen body passed through an exactly parabolic heliocentric state after the Sun's
birth, and its mass lies within `40 G M_E / c^2`. -/
def Result (w : World) : Prop :=
  ∃ j : Fin w.S.k, ∃ t ∈ Set.Icc w.S.sunBirth w.S.now,
    energy (w.S.G * (w.S.sunMass + w.S.mass j)) (w.actual.bpos j t) (w.actual.bvel j t) = 0 ∧
    w.S.radius j ≤ 40 * w.S.G * w.S.earthMass / w.S.c ^ 2
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The title promises more than `Result` gives, and the English adds claims that are not in it.
  - The title says "a captured Planet Nine black hole was once parabolic". `Result` only says that *some unseen body* `j` has a zero-energy moment and radius ≤ 40 G M_E/c². It doesn't say that `j` is the body that shapes the orbits, that it is a black hole, that it is primordial, or that it was captured.
  - The title says "under", but `Result` uses ≤.
  - "Smaller than a football" is an extra claim, and it is wrong. A radius of 40 G M_E/c² is about 17.7 cm, so the diameter is about 35 cm. A size-5 football is about 22 cm across.
- **FROM_WILD.** Neither conjunct depends on the wild part of the hypothesis.
  - **Conjunct 1:** This is the intermediate value theorem applied to `Captured`, which is defined as "energy > 0 at s, energy < 0 at tc". Continuity comes from the Newtonian modelling assumptions in `BodiesObey`. Anything that was captured in this sense crosses zero energy, whether it is a free-floating planet or a black hole. The primordial black hole nature plays no role. The statement is basically a restatement of how capture is defined.
  - **Conjunct 2:** This just chains two definitions: r ≤ 2Gm/c² and m ≤ 20 M_E. The 20 M_E cap is a modelling choice put in `FewEarthMasses`, not physics.
  - **Physically**, "exactly parabolic in the osculating two-body sense" is trivial, and it is not an observable. "Within 40 G M_E/c²" is weaker than the Schwarzschild radius that is already known: about 4.4 cm for 5 M_E.
  - Nothing here touches the actual prediction (an annihilation signal from the microhalo). The result is not worth keeping.
- **NOVELTY.** The size of a Planet Nine primordial black hole is stated in the source paper and in press coverage: a 5 M_E black hole is about 5 cm in "actual size" (Technology Review) and "grapefruit-sized" (NOVA/PBS). The arXiv listing says the paper includes an exact-scale illustration of a 5 Earth-mass black hole. Scholtz and Unwin's whole capture scenario implies a transition from unbound to bound. Search used: "Planet Nine primordial black hole Schwarzschild radius size grapefruit Scholtz Unwin capture".
  - https://arxiv.org/abs/1909.11090v1
  - https://www.technologyreview.com/2019/09/30/410/is-planet-9-actually-a-primordial-black-hole/
  - https://www.pbs.org/wgbh/nova/article/planet-nine-primordial-black-hole
  - https://physics.aps.org/articles/v13/s97
