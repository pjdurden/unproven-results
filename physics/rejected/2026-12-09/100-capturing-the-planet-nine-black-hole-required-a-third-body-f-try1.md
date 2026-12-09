# Capturing the Planet Nine black hole required a third-body force that drained its orbital energy

- Hypothesis: #100 Planet Nine is a primordial black hole ([file](../../hypotheses/100-planet-nine-is-a-primordial-black-hole.md), [Lean](../../formal/H100.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [100-capturing-the-planet-nine-black-hole-required-a-third-body-f-try1.lean](100-capturing-the-planet-nine-black-hole-required-a-third-body-f-try1.lean)

## Result

Take the force per unit mass on an unseen body from everything except the Sun: the known planets, stars and the Galaxy, plus the other unseen bodies, with their direct and indirect terms. Call it the third-body acceleration. The Result says that some unseen body had, at some moment strictly between the Sun's birth and now, a velocity at an obtuse angle to its third-body acceleration. At that moment the third bodies were doing negative work on it. They were taking away its two-body (Sun plus body) orbital energy.

This is the classical rule that capture is impossible in a pure two-body problem. If the hypothesis holds, a dissipative encounter with a third party must actually have happened inside the Solar System's lifetime.

## How it follows from the hypothesis

1. `body_ne_zero`: on `[sunBirth, now]` each unseen body avoids the occupied set, and that set always contains the Sun at the origin. So its position is never zero.
2. `energy_hasDeriv`: for any smooth path `x` with velocity `v`, acceleration `a`, and `x ≠ 0`, the Kepler energy `‖v‖²/2 − μ/‖x‖` has time derivative `⟪v, a⟫ + μ⟪v, x/‖x‖³⟫`. The proof writes `‖x‖ = √⟪x,x⟫` and combines the derivatives of the inner product, the square root and the inverse.
3. `energy_deriv_body`: put in the body's equation of motion. Its acceleration is the third-body acceleration minus `G(M_sun + m_j)·x/‖x‖³`. Taking μ = G(M_sun + m_j), the Kepler terms cancel. The derivative of the body's two-body energy is then exactly the power `⟪v, third-body acceleration⟫`.
4. `main`: the hypothesis gives a captured body `j` and times `sunBirth ≤ s < tc ≤ now`. Its energy is positive at `s` and negative at `tc`.
   - By step 3 the energy is differentiable, and therefore continuous, on `[s, tc]`.
   - The mean value theorem gives some `c` in `(s, tc)` where the power equals `(E(tc) − E(s))/(tc − s)`.
   - That ratio is negative, and `c` lies in `(sunBirth, now)`.

## Why the hypothesis is needed

The Result asks for an unseen body that lost energy to third bodies. In the world `eW` (no unseen bodies at all, and every axiom of `World` satisfied) there is no such body, so the Result fails there (`needs`). The bound-orbit and Newtonian structure of a `World` cannot produce such an event by themselves. It is the capture clause of the hypothesis that forces it: an unbound-to-bound transition of the black hole about the Sun.

```lean
/-- Acceleration of unseen body `j` due to everything except the Sun
(known planets, stars, Galaxy and the other unseen bodies). -/
def Setting.thirdAcc (S : Setting) (h : History S.k S.n) (j : Fin S.k) (t : ℝ) : E3 :=
  S.testAcc (Finset.univ.erase j) h t (h.bpos j t) + (S.G * S.sunMass) • pull (h.bpos j t)

/-- At some moment since the Sun's birth, the non-solar forces were removing orbital
energy from some unseen body (negative power). -/
def Result (w : World) : Prop :=
  ∃ j, ∃ t ∈ Set.Ioo w.S.sunBirth w.S.now,
    inner ℝ (w.actual.bvel j t) (w.S.thirdAcc w.actual j t) < 0
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The formal Result says that *some* unseen body j, at some time t in (sunBirth, now), has ⟪v_j, a_third⟫ < 0. The English body text describes this correctly. The English title does not. It says "Capturing the **Planet Nine black hole** required a third-body force." The Result never says the body that lost energy is the one that does the shaping, the black hole, or the captured body. It is an existential over any j. The proof does use the captured j, but the stated Result is weaker than the title. The closing line "a dissipative encounter … must actually have happened" also overstates it. Negative third-body power at one instant shows that energy was exchanged with third bodies, not that anything was dissipated. In a conservative N-body system there is no dissipation; the energy just moves to the other bodies. Because of these overclaims, MATCH is NO.
- **FROM_WILD.** The proof uses only the `Captured` clause: two-body energy positive at s and negative at tc. Add the identity dE/dt = ⟪v, a_third⟫ when μ = G(M_sun + m_j), apply the mean value theorem, and the Result follows. `IsBlackHole`, `IsPrimordial`, `FewEarthMasses`, `Shapes` and uniqueness are never used. The same theorem holds for any body that goes from unbound to bound: a rock, a rogue planet, or a star-cluster capture of an ordinary Planet Nine. That is the textbook result that a pure two-body system cannot capture. The wild part (a primordial black hole) carries no weight. The `notAlways` and `eW` "needs" argument only shows that a world with zero bodies fails the Result, which is trivial. It does not show that the black-hole content is needed. "Captured" is also a modelling assumption added to the Scholtz–Unwin hypothesis, not its novel content.
- **NOVELTY.** The physics is standard. It is the energy-balance form of the result that capture needs a third body or dissipation (Chazy and Hill-type arguments, standard in celestial mechanics). The search found:
  - The general statement that an unbound PBH stays unbound without dissipation or extra degrees of freedom ([arXiv:2606.02700](https://arxiv.org/pdf/2606.02700)).
  - The statement that capture during a flyby needs energy loss to a third body ([arXiv:1603.07247](https://arxiv.org/pdf/1603.07247v1)).
  - Planet Nine capture via a third body in the Sun's birth cluster, already studied for an ordinary planet ([IOP ApJ acb5a1](https://iopscience.iop.org/article/10.3847/1538-4357/acb5a1); [ORA Oxford](https://ora.ox.ac.uk/objects/uuid:c17c7d47-cbcb-4fc6-87d6-c9b9f5ef64bd/files/r3x816n36j)).
- **Verdict:** don't keep it. It is a correct formalization of a classical lemma, but the hypothesis is only decoration on it.

Sources:
- [The Life and Death of Stars That Capture Primordial Black Holes (arXiv:2606.02700)](https://arxiv.org/pdf/2606.02700)
- [arXiv:1603.07247](https://arxiv.org/pdf/1603.07247v1)
- [IOP ApJ 10.3847/1538-4357/acb5a1](https://iopscience.iop.org/article/10.3847/1538-4357/acb5a1)
- [ORA Oxford](https://ora.ox.ac.uk/objects/uuid:c17c7d47-cbcb-4fc6-87d6-c9b9f5ef64bd/files/r3x816n36j)
- [Implementing Tidal and GW Energy Losses in Few-body Codes (arXiv:1803.08215)](https://arxiv.org/pdf/1803.08215)
