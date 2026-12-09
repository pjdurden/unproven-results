# A captured Planet Nine black hole must have lost orbital energy to non-solar forces

- Hypothesis: #100 Planet Nine is a primordial black hole ([file](../../hypotheses/100-planet-nine-is-a-primordial-black-hole.md), [Lean](../../formal/H100.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [100-a-captured-planet-nine-black-hole-must-have-lost-orbital-ene-try3.lean](100-a-captured-planet-nine-black-hole-must-have-lost-orbital-ene-try3.lean)

## Result
Assume a World satisfies the hypothesis. Then there is a body that shapes the outer orbits and a time `t`, strictly between the Sun's birth and now, at which the forces on that body other than the Sun's pull were removing its heliocentric orbital energy (`tidalPower < 0`). Those forces are the known field (planets, passing stars, the Galaxy) together with the pull of any other unseen bodies, direct and indirect terms included.

The quantity is the power per unit mass, `⟨v, P⟩`. Here `v` is the body's heliocentric velocity and `P` is its acceleration minus the two-body Keplerian term `-G(M_sun + m) x/|x|³`. The Sun alone cannot capture a black hole. A third agent must have been taking energy out of its orbit during the period the hypothesis puts it in the Solar System.

## How it follows from the hypothesis
1. From `Hypothesis` take the body `j` with `Shapes w j` and `Captured w j`. Capture gives times `sunBirth ≤ s < tc ≤ now` with two-body energy `E(s) > 0` and `E(tc) < 0`, where `E = |v|²/2 - G(M+m)/|x|`.
2. `bodies_obey` holds on `[sunBirth, now]`. On that interval the body never sits on the Sun (`0 ∈ occupied t`, the body is not in `occupied t`), and it moves under Newton's law. Its acceleration is `testAcc(others) - G m pull(x)`, which equals `-G(M+m) pull(x) + P`.
3. Lemma `energy_deriv`: for any path with `x' = v`, `v' = a` and `x ≠ 0`, the energy `|v|²/2 - μ/|x|` has derivative `⟨v, a + μ x/|x|³⟩`. The proof uses the chain rule for `|v|²`, for `|x| = √(|x|²)` and for `1/|x|`. Put in the Newtonian `a` and the Keplerian part cancels, leaving `dE/dt = ⟨v, P⟩ = tidalPower`.
4. So `E` is differentiable, and therefore continuous, on `[s, tc]`. The mean value theorem gives `c ∈ (s, tc)` with `tidalPower(c) = (E(tc) - E(s))/(tc - s)`.
5. That slope is negative because `E(tc) < 0 < E(s)` and `tc > s`. Also `sunBirth ≤ s < c < tc ≤ now`.

## Why the hypothesis is needed
`Result` asks for a body that shapes the outer orbits and has a moment of negative tidal power. A world with no unseen bodies at all (the frozen `eW`, with `k = 0`) satisfies every axiom of `World`, yet no such body exists there, so `Result` fails. In the proof, the negative power comes from the capture clause (the energy changes sign) combined with Newtonian motion. Without capture, a body on a bound or unbound two-body orbit carries no such requirement.

```lean
/-- Non-Keplerian acceleration of unseen body `j`: known field plus the other unseen bodies
(its heliocentric acceleration minus the two-body Sun term). -/
def perturb (w : World) (j : Fin w.S.k) (t : ℝ) : E3 :=
  w.S.testAcc (Finset.univ.erase j) w.actual t (w.actual.bpos j t) +
    (w.S.G * w.S.sunMass) • pull (w.actual.bpos j t)

/-- Power per unit mass delivered to body `j` by the non-Keplerian forces. -/
def tidalPower (w : World) (j : Fin w.S.k) (t : ℝ) : ℝ :=
  inner ℝ (w.actual.bvel j t) (perturb w j t)

/-- Some body shapes the outer orbits, and at some time after the Sun's birth the
non-solar forces were draining its heliocentric orbital energy. -/
def Result (w : World) : Prop :=
  ∃ j, Shapes w j ∧ ∃ t, w.S.sunBirth < t ∧ t < w.S.now ∧ tidalPower w j t < 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The "Result" section of the English describes `Result` correctly. It gives a body `j` with `Shapes w j` and a time `t` with `sunBirth < t < now` and `⟨v, P⟩ < 0`, where `P` is the acceleration minus `-G(M+m)x/|x|³`. That is what `perturb + bodiesObey` produce. The headline, "A captured Planet Nine black hole must have lost…", overstates it a little: `Result` says nothing about a black hole, primordial origin or mass. The body of the text claims nothing beyond `Result`, so I'm counting it as a match. The weak spot is the headline's framing.
- **From the wild part.** The proof uses one conjunct of the hypothesis, `Captured` (two-body energy positive at `s`, negative at `tc`), plus the modelling assumption `bodies_obey`. With those it is just the work–energy theorem followed by the mean value theorem. `IsBlackHole`, `IsPrimordial` and `FewEarthMasses` play no part, and neither does the uniqueness clause. `Shapes` is only carried through to the conclusion. The same statement holds for any captured object: a rock, a free-floating planet, or Planet Nine as an ordinary ice giant. So the wild content, "it's a PBH", does no work. The `eW` counterexample only shows that you need some body to exist; it doesn't show that you need a black hole. In effect this is a restatement of "captured ⇒ energy was removed by a third agent", with `Captured` defined as an energy sign change.
- **Novelty.** This is textbook. In the Newtonian two-body problem, orbital energy is conserved, so going from unbound to bound needs a third body or dissipation. The Planet Nine capture literature models capture as multi-body scattering for exactly this reason: Li & Adams 2016 work with three-body cross sections, Parker et al. 2017 use N-body runs of the Sun's birth cluster, and Goulinski & Ribak 2018 study capture by a star with a bound planet. One web search done: "capture of Planet Nine free-floating planet requires three-body interaction…". It didn't return a paper that states the energy argument outright, but the argument is standard celestial mechanics and needs no citation.
- **Verdict.** Not worth keeping. The result is correct, but it's trivial physics and doesn't depend on the PBH hypothesis.

Sources:
- [Li & Adams 2016, Interaction Cross Sections and Survival Rates for Proposed Solar System Member Planet Nine](https://arxiv.org/pdf/1602.08496)
- [Parker et al. 2017, Was Planet 9 captured in the Sun's natal star-forming region?](https://arxiv.org/pdf/1709.00418)
- [Goulinski & Ribak, Capture of free-floating planets by planetary systems](https://phsites.technion.ac.il/publications/eribak/GoulinskiRibakCaptureOfFree-floatingPlanetsByPlanetarySystems.pdf)
- [arXiv 1705.10332](https://www.arxiv.org/abs/1705.10332)
