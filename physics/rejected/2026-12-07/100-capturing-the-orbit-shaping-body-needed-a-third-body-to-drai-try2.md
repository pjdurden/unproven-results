# Capturing the orbit-shaping body needed a third body to drain its orbital energy

- Hypothesis: #100 Planet Nine is a primordial black hole ([file](../../hypotheses/100-planet-nine-is-a-primordial-black-hole.md), [Lean](../../formal/H100.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [100-capturing-the-orbit-shaping-body-needed-a-third-body-to-drai-try2.lean](100-capturing-the-orbit-shaping-body-needed-a-third-body-to-drai-try2.lean)

## Result
Suppose the hypothesis holds. Then some body shapes the outer orbits. At some instant between the Sun's birth and now, the forces on that body other than the Sun's pull did negative work on its heliocentric orbit. Those forces are the known field (planets, stars, Galaxy) plus all the other unseen bodies.

Write x(t) and v(t) for the body's heliocentric position and velocity, and P(t) for that non-solar acceleration, including the indirect terms. Then at some t in [sunBirth, now]:

⟨v(t), P(t)⟩ < 0.

So the Sun alone could never have captured the black hole. In the Sun–hole two-body problem, its Kepler energy would have stayed fixed. Some third agent had to be acting on it, at a definite moment, and removing energy from it.

## How it follows from the hypothesis
1. From `Hypothesis` take the shaping body j and its capture data. These are times sunBirth ≤ s < tc ≤ now with E(s) > 0 and E(tc) < 0, where E(t) is the energy with μ = G(M☉ + m_j).
2. For every t in [s, tc], `bodies_obey` gives three facts. x' = v. v' equals the testAcc expression. And x(t) is not in the occupied set, which contains the Sun at 0, so x(t) ≠ 0.
3. Algebra (`acc_eq`): the body's acceleration equals P(t) − μ·x/|x|³. This uses G·M☉ + G·m_j = G(M☉ + m_j).
4. Energy balance (`energy_deriv`): when x ≠ 0, E is differentiable and E' = ⟨v, P⟩. The proof uses d|v|²/dt = 2⟨v, a⟩, |x| = √(|x|²), the chain rule for 1/|x|, and a cancellation of the μ⟨x, v⟩/|x|³ terms.
5. Mean value theorem on [s, tc]: some c in (s, tc) has ⟨v(c), P(c)⟩ = (E(tc) − E(s))/(tc − s). The numerator is negative and the denominator is positive, so the power is negative. Also c lies in [sunBirth, now].

## Why the hypothesis is needed
The engine of the result is the capture clause: the body went from unbound to bound after the Sun was born. Without it, nothing forces any change in the body's Kepler energy. A body that was always bound, or that was never perturbed, needs no negative power at all. The existence part of the result also needs a shaping body, which only the hypothesis supplies.

`needs` uses the empty Solar System `eW`, a valid `World` with no unseen bodies. There, no body shapes the orbits, so `Result` fails.

```lean
/-- Heliocentric acceleration on unseen body `j` from everything except the Sun:
the known field plus the other unseen bodies (direct and indirect terms). -/
def perturbation (w : World) (j : Fin w.S.k) (t : ℝ) : E3 :=
  w.S.known t (w.actual.bpos j t) +
    ∑ i ∈ Finset.univ.erase j, (w.S.G * w.S.mass i) •
      (pull (w.actual.bpos i t - w.actual.bpos j t) - pull (w.actual.bpos i t))

/-- Power delivered by the non-solar forces to the heliocentric orbit of body `j`. -/
def extPower (w : World) (j : Fin w.S.k) (t : ℝ) : ℝ :=
  inner ℝ (w.actual.bvel j t) (perturbation w j t)

/-- Some body shapes the outer orbits, and at some moment between the Sun's birth and now
the non-solar forces were draining its orbital energy. -/
def Result (w : World) : Prop :=
  ∃ j, Shapes w j ∧ ∃ t ∈ Set.Icc w.S.sunBirth w.S.now, extPower w j t < 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The formal `Result` says that some body shapes the outer orbits, and that at some time t in [sunBirth, now] we have ⟨v_j(t), P_j(t)⟩ < 0. Here P_j is the known field plus the direct and indirect pulls of the other unseen bodies. The English statement in the "Result" section says exactly this. The title and the lines "the Sun alone could never have captured…" and "some third agent had to be acting" go a little further. They are an informal gloss on the same inequality: a nonzero non-solar acceleration that does negative work. They add no extra formal content, so the match is acceptable. One caveat: the "third agent" can be the `known` field, which is arbitrary. In the witness it is a hand-built field (`wKn`), not a physical body.
- **FROM_WILD.** The proof uses only three things: the `Captured` clause (Kepler energy goes from positive at s to negative at tc), the Newtonian equation of motion in `BodiesObey`, and the existence of the shaping body. From these it applies the energy-balance identity dE/dt = ⟨v, P⟩ and the mean value theorem. The parts of the hypothesis that make it wild are never used: `IsBlackHole`, `IsPrimordial`, `FewEarthMasses`, and uniqueness. The result is the same for any captured Planet Nine, whether a rock, an ice giant or a black hole. "Captured" is the ordinary scenario for a captured Planet Nine, not the primordial-black-hole part. The content is the standard textbook fact that a conservative two-body Kepler problem cannot turn a hyperbolic orbit into a bound one. Energy has to be removed by a third body or by dissipation. The model is Newtonian with no gravitational-wave or tidal terms, so a third body is the only route. The hypothesis does no real work beyond supplying the capture data. The `needs` argument (an empty world with no shaping body) only shows that an existence clause is needed. That is trivial.
- **NOVELTY.** This is classical, going back to the Chazy and Hill results on the impossibility of capture without energy exchange. It is also standard for irregular-satellite and comet capture, which work through three-body or dissipative capture. Capturing Planet Nine itself is already modelled as an interaction with the birth cluster or with other bodies: Li & Adams 2016, Mustill, Raymond & Davies 2016, and Parker et al. 2017. My search turned up only the general capture-physics papers below. The Planet Nine capture citations are from my own knowledge, not from that search.
- **Verdict:** not worth keeping. It is a correct but generic energy-conservation corollary, attached to a hypothesis whose distinctive content it ignores.

Sources:
- [Three-Body Capture of Irregular Satellites: Application to Jupiter (arXiv:0911.1369)](https://arxiv.org/pdf/0911.1369)
- [Use of the two-body energy to study problems of escape/capture (Cambridge)](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/7C3BA57B428663A3DFD2C8981A5D3B00/S1743921304008968a.pdf/use_of_the_twobody_energy_to_study_problems_of_escapecapture.pdf)
- [Dissipative Evolution of Unequal Mass Binary-Single Interactions (arXiv:1706.03776)](https://arxiv.org/pdf/1706.03776)
- [ORA Oxford capture paper](https://ora.ox.ac.uk/objects/uuid:c17c7d47-cbcb-4fc6-87d6-c9b9f5ef64bd/files/r3x816n36j)
- [arXiv:2203.09646](https://web3.arxiv.org/pdf/2203.09646)
- [arXiv:1706.03159](https://pdf.arxiv.org/pdf/1706.03159)
- [RMxAA 61-3](https://www.astroscu.unam.mx/rmaa/RMxAA..61-3/PDF/RMxAA..61-3_gsiqueli-IX.pdf)
- [COBEM2005-0527](https://abcm.org.br/app/webroot/anais/cobem/2005/PDF/COBEM2005-0527.pdf)
- [arXiv:gr-qc/0206059](https://arxiv.org/pdf/gr-qc/0206059)
