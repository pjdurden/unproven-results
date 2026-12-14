# The body that shapes the outer orbits once had exactly zero orbital energy, and outside forces took energy from it

- Hypothesis: #100 Planet Nine is a primordial black hole ([file](../../hypotheses/100-planet-nine-is-a-primordial-black-hole.md), [Lean](../../formal/H100.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [100-the-body-that-shapes-the-outer-orbits-once-had-exactly-zero-try2.lean](100-the-body-that-shapes-the-outer-orbits-once-had-exactly-zero-try2.lean)

## Result

Take any Solar System in which a captured primordial black hole of a few Earth masses is the one body that shapes the outer orbits. That body, call it j, has two properties:

1. **It once sat exactly on the bound/unbound boundary.** At some time between the Sun's birth and now, its two-body energy relative to the Sun, `|v|²/2 − G(M☉+m)/|x|`, was exactly zero. Its orbit around the Sun was momentarily parabolic.
2. **Some force other than the Sun took energy from it.** At some time strictly between the Sun's birth and now, the force on it that does not come from the Sun did negative work. This force combines the field of the known planets, stars and Galaxy with the pulls of the other unseen bodies (direct and indirect terms). Written out, `⟪v_j, a_pert⟫ < 0`, where `a_pert = known(t, x_j) + Σ_{i≠j} G m_i (pull(x_i − x_j) − pull(x_i))`.

So in this framework a Sun and a black hole cannot capture each other on their own. Point 2 is stated as a fact about one specific force field: it is the exact rate at which the two-body energy changes.

## How it follows from the hypothesis

1. From `Hypothesis` take the body j. It shapes the outer orbits and was captured. Capture gives times s < tc in [sunBirth, now] with E(s) > 0 and E(tc) < 0. Here E(t) is the two-body energy with μ = G(M☉ + m_j).
2. For every t in [s, tc], `BodiesObey` gives three things. The body is not at an occupied place, so it is not at the Sun and x_j(t) ≠ 0. Its position has derivative v_j. Its velocity has derivative `testAcc(univ∖{j}) − G m_j pull(x_j)`.
3. Lemma `sq_deriv`: the derivative of |f|² is 2⟪f, f'⟫. Lemma `energy_deriv`: it handles |x| through √(|x|²) and then takes the quotient μ/|x|. Together they give dE/dt = ⟪v, a⟫ + μ |x|⁻³ ⟪x, v⟫.
4. Lemma `power_eq`: the body's acceleration is a_pert − G(M☉ + m_j)·x/|x|³. The Kepler term cancels exactly against μ|x|⁻³⟪x, v⟫, which leaves dE/dt = ⟪v_j, a_pert⟫.
5. E is differentiable on [s, tc], so it is continuous there. The intermediate value theorem then gives t₀ in [s, tc] with E(t₀) = 0. This is point 1.
6. By the mean value theorem there is c in (s, tc) with ⟪v_j(c), a_pert(c)⟫ = (E(tc) − E(s))/(tc − s) < 0. This is point 2. Also sunBirth ≤ s < c < tc ≤ now.

## Why the hypothesis is needed

`Result` claims that a shaping body exists and that it has a capture history. In the World with no unseen bodies (`eW`, k = 0), no body shapes anything, so `Result` fails. The theorem `needs` shows this.

The content of the result comes from the wild parts of the hypothesis: the switch from unbound to bound, plus Newtonian motion of the body throughout [sunBirth, now]. Neither the definitions nor the `Setting` fields assume any change of energy. The argument has to rebuild the energy derivative from the equations of motion and show that the Kepler term cancels exactly.

```lean
/-- Heliocentric acceleration of unseen body `j` from everything except the Sun:
the known field plus the direct and indirect pulls of the other unseen bodies. -/
def pert (w : World) (j : Fin w.S.k) (t : ℝ) : E3 :=
  w.S.known t (w.actual.bpos j t) +
    ∑ i ∈ Finset.univ.erase j, (w.S.G * w.S.mass i) •
      (pull (w.actual.bpos i t - w.actual.bpos j t) - pull (w.actual.bpos i t))

/-- Some body shaping the outer orbits had, at some moment, exactly zero two-body energy
relative to the Sun, and at some moment the non-solar forces on it did negative work. -/
def Result (w : World) : Prop :=
  ∃ j : Fin w.S.k, Shapes w j ∧
    (∃ t, w.S.sunBirth < t ∧ t < w.S.now ∧
      inner ℝ (w.actual.bvel j t) (pert w j t) < 0) ∧
    (∃ t, w.S.sunBirth ≤ t ∧ t ≤ w.S.now ∧
      energy (w.S.G * (w.S.sunMass + w.S.mass j)) (w.actual.bpos j t)
        (w.actual.bvel j t) = 0)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**Match.** The English text says what `Result` says.
- Point 1: some time t with sunBirth ≤ t ≤ now has two-body energy E = 0, using μ = G(M☉+m).
- Point 2: some time strictly inside (sunBirth, now) has ⟪v_j, a_pert⟫ < 0.
- Small issues: the English says "the body", but `Result` only says ∃ j with `Shapes`. In the setting of the hypothesis that body is unique, so this does no harm. "A Sun and a black hole cannot capture each other on their own" is a fair reading of point 2.

**From the wild part.** No. The proof uses only the `Captured` clause (E(s) > 0 and later E(tc) < 0) and the Newtonian equations of motion, which are modelling assumptions in `BodiesObey`. Given those, the result is just the intermediate value theorem and the mean value theorem applied to dE/dt = ⟪v, a_pert⟫.
- None of the actual claim is used: `IsBlackHole`, `IsPrimordial`, `FewEarthMasses`, the uniqueness clause, and the `Shapes` content (clustering and the counterfactual) play no part. `Shapes` is only copied into the conclusion.
- The same result holds for any captured point mass in any Newtonian system, whether it is a rock, a planet or a PBH. "Captured" is not the wild part of the proposal. Capture is needed by any captured-Planet-Nine scenario, and Scholtz–Unwin borrow it from the ordinary captured-planet literature.
- So the hypothesis is used in a decorative way. The physics in the conclusion is a textbook corollary of energy conservation in the two-body problem.
- The `needs` example (k = 0) only shows that the existential needs some body. It does not show that the PBH content matters.

**Novelty.** Known. In the two-body Kepler problem the energy is conserved, so a hyperbolic orbit cannot become elliptic without a third body or dissipation. Capture by a third body taking energy away is the standard mechanism: Chazy's classification, and the "inverse slingshot". The PBH-capture papers state it outright: "Pure two-body gravity (PBH + star) cannot produce permanent capture", and they model capture through a third body (a planet), gas drag or gravitational-wave emission. The zero-energy crossing is just continuity of E. Searched: "gravitational capture impossible two-body problem third body energy dissipation primordial black hole Planet Nine capture".
- https://arxiv.org/pdf/2606.02700 (says two-body PBH capture is impossible; capture goes through a planet as third body)
- https://arxiv.org/pdf/2205.09756 (lists energy sinks for PBH capture: gravitational waves, few-body exchange, gas drag)
- https://ar5iv.arxiv.org/html/2205.09756
- https://pdf.arxiv.org/pdf/2301.13471 (Planet-Nine-as-captured-PBH hypothesis; capture from the halo is very unlikely)

**Verdict.** Discard. The result is a correct but generic energy-conservation statement and is not about primordial black holes.
