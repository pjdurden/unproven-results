# A captured few-Earth-mass black hole had a moment of exactly parabolic motion

- Hypothesis: #100 Planet Nine is a primordial black hole ([file](../../hypotheses/100-planet-nine-is-a-primordial-black-hole.md), [Lean](../../formal/H100.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [100-a-captured-few-earth-mass-black-hole-had-a-moment-of-exactly-try1.lean](100-a-captured-few-earth-mass-black-hole-had-a-moment-of-exactly-try1.lean)

## Result
Assume the body shaping the outer Solar System is a captured primordial black hole of a few Earth masses. Then some body `j` satisfies two conditions:

1. **It fits in a ball of a few centimetres.** Its radius `R` obeys `R c² ≤ 40 G M_⊕`. With real constants, `2 G M_⊕ / c²` is about 9 mm, so `R` is at most about 18 cm.
2. **Its capture passed through an exactly parabolic state.** At some time `t` with `sunBirth ≤ t < now`, its two-body Keplerian energy about the Sun was exactly zero:
   `‖v‖²/2 = G (M_☉ + m_j) / ‖x‖`.

   At that instant the body moved at exactly the local escape speed. A capture therefore cannot jump from a hyperbolic orbit to a bound one. The Newtonian equations force a moment when the body was marginally bound.

## How it follows from the hypothesis
1. Unpack the hypothesis to get the body `j`, the inequality `R ≤ 2 G m_j / c²` (black hole), the bound `m_j ≤ 20 M_⊕` (few Earth masses), and the capture data: times `s < t_c ≤ now` with `s ≥ sunBirth`, positive energy at `s`, and negative energy at `t_c`.
2. Radius bound: multiply the black-hole inequality by `c² > 0`. This gives `R c² ≤ 2 G m_j`. Since `G > 0` and `m_j ≤ 20 M_⊕`, it follows that `R c² ≤ 40 G M_⊕`.
3. On `[sunBirth, now]` the bodies obey Newton's law. So the position and velocity of `j` have derivatives there, which makes them continuous.
4. The body never sits on an occupied place, and the Sun's place (the origin) is always occupied. So `x(t) ≠ 0`, the term `μ/‖x(t)‖` is continuous, and the energy `‖v‖²/2 - μ/‖x‖` is continuous along `[s, t_c]`.
5. The energy is positive at `s` and negative at `t_c`. By the intermediate value theorem it vanishes at some `t` in `[s, t_c]`.
6. `t ≠ t_c`, because the energy at `t_c` is strictly negative. So `t < t_c ≤ now`, and also `t ≥ s ≥ sunBirth`.

## Why the hypothesis is needed
Some Solar Systems allowed by the framework contain no unseen bodies at all, for example the world `eW` with `k = 0`. In such a world no body exists to be small or to pass through a parabolic state, so the Result fails. The compact body, its mass range and its capture history all come from the hypothesis. The capture history is what produces the sign change in energy, and that sign change is what the intermediate value theorem needs.

```lean
/-- The shaping body fits inside a ball of radius `40 G M_earth / c^2`, and at some moment
between the birth of the Sun and the present its two-body energy about the Sun was exactly
zero (a marginally bound, parabolic passage). -/
def Result (w : World) : Prop :=
  ∃ j : Fin w.S.k,
    w.S.radius j * w.S.c ^ 2 ≤ 40 * w.S.G * w.S.earthMass ∧
    ∃ t, w.S.sunBirth ≤ t ∧ t < w.S.now ∧
      energy (w.S.G * (w.S.sunMass + w.S.mass j)) (w.actual.bpos j t) (w.actual.bvel j t) = 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH.** The English mostly matches Result. Both say "some body j", and Result does not require j to be the shaping body. The radius bound R·c² ≤ 40·G·M⊕ is stated exactly. The parabolic moment, a t with sunBirth ≤ t < now and two-body energy exactly zero, is also stated exactly. Calling this "exactly the local escape speed" is fine, as long as it means the two-body escape speed, not the true motion under perturbations from the known field. Two small overstatements, neither changing the logical claim:
- "A ball of a few centimetres" is loose. The stated bound is up to about 18 cm.
- "The Newtonian equations force a moment" overstates things. Only continuity is used: the derivatives exist, so position and velocity are continuous.

**FROM_WILD.** No. Both parts of Result come from definitions and basic mathematics, not from the "primordial black hole" part of the hypothesis.
1. The radius bound is pure arithmetic: combine the inequality that defines `IsBlackHole` (R ≤ 2Gm/c²) with the upper limit in `FewEarthMasses` (m ≤ 20 M⊕). This is the standard Schwarzschild-radius estimate.
2. The parabolic moment uses the intermediate value theorem on the energy, given the sign change written into the definition of `Captured` (positive energy at s, negative at t_c). It holds for any object captured from an unbound orbit, whether a planet, a rock or a black hole.
3. `IsPrimordial`, `Shapes`, the uniqueness clause and the dark-matter microhalo are never used. The "black hole" part only supplies a definitional inequality. The "Why the hypothesis is needed" section only shows that the k = 0 world has no body at all. That is a trivial existence point, not a dependence on the wild physics.

Overall, Result is a restatement of the modelling definitions combined with the intermediate value theorem.

**NOVELTY.** Both pieces are known:
- **Size:** Scholtz & Unwin's own paper includes an exact-scale illustration of a 5 Earth-mass black hole, about 5 cm across ([arXiv 1909.11090](https://arxiv.org/abs/1909.11090v1), [MIT Technology Review](https://www.technologyreview.com/2019/09/30/410/is-planet-9-actually-a-primordial-black-hole/amp/)).
- **Parabolic moment:** that a capture must pass through zero energy is textbook continuity of orbital energy, and needs no source.

Other sources checked: [PRL DOI](https://doi.org/10.1103/physrevlett.125.051103), [ADS](https://ui.adsabs.harvard.edu/abs/2020PhRvL.125e1103S), [APS Physics](https://physics.aps.org/articles/v13/s97).

Verdict: not worth keeping.
