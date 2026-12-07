# The body that shapes the outer orbits can only have been captured if non-solar forces did negative work on it

- Hypothesis: #100 Planet Nine is a primordial black hole ([file](../../hypotheses/100-planet-nine-is-a-primordial-black-hole.md), [Lean](../../formal/H100.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [100-the-body-that-shapes-the-outer-orbits-can-only-have-been-cap-try2.lean](100-the-body-that-shapes-the-outer-orbits-can-only-have-been-cap-try2.lean)

## Result
Take any World where the hypothesis holds. Then there is an unseen body that shapes the outer orbits, and at some moment between the Sun's birth and now, the non-solar forces on it did negative work on its heliocentric motion. Here "non-solar forces" means the known field (planets, stars, Galaxy) plus the direct and indirect pull of the other unseen bodies. In symbols, ⟨v, P⟩ < 0, where v is the body's velocity and P is its heliocentric acceleration minus the two-body Kepler term −G(M☉+m)x/|x|³.

So the Sun alone cannot capture a primordial black hole. Under a pure two-body Sun plus black hole interaction, the orbital energy would be conserved, and an unbound body would stay unbound. The capture in the hypothesis therefore requires a third party that removed orbital energy at some moment.

## How it follows from the hypothesis
1. From `Hypothesis`, take the body j that shapes the orbits and its `Captured` witness. This gives times s < t_c in [t☉, now] with two-body energy E(s) > 0 and E(t_c) < 0, using μ = G(M☉+m_j).
2. (`acc_eq`) The body obeys Newton's law, so its acceleration is −μ x/|x|³ + P, where P is the known field plus the other unseen bodies' terms (`Setting.perturb`).
3. (`energy_deriv`) At any point where x ≠ 0, the energy E = |v|²/2 − μ/|x| has derivative ⟨v, P⟩. The proof uses d|v|² = 2⟨v,a⟩, d|x| = ⟨x,v⟩/|x| (written as √|x|²), and the chain rule for μ/|x|. The Kepler term cancels exactly. The condition x ≠ 0 holds because the body never occupies the Sun's place (`sun_mem` plus the no-collision clause).
4. Suppose ⟨v, P⟩ ≥ 0 throughout [t☉, now]. By the mean value theorem on [s, t_c], some c satisfies ⟨v,P⟩(c) = (E(t_c) − E(s))/(t_c − s) < 0. That is a contradiction.

## Why the hypothesis is needed
If a World has no unseen body, no body shapes anything and no body is captured, so `Result` fails (`needs`, using the empty World). The key ingredient is the capture clause: the change from positive to negative Kepler energy is what forces negative work. A body that has always been bound, or one moving in the Sun's field alone, would not have to show it.

```lean
/-- Heliocentric acceleration on unseen body `j` beyond the two-body Kepler term: the known
field plus the direct and indirect pull of the other unseen bodies. -/
def Setting.perturb (S : Setting) (h : History S.k S.n) (j : Fin S.k) (t : ℝ) : E3 :=
  S.known t (h.bpos j t) +
    ∑ i ∈ Finset.univ.erase j,
      (S.G * S.mass i) • (pull (h.bpos i t - h.bpos j t) - pull (h.bpos i t))

/-- Some body that shapes the outer orbits has, at some moment since the Sun's birth,
had negative work done on it by non-solar forces. -/
def Result (w : World) : Prop :=
  ∃ j : Fin w.S.k, Shapes w j ∧ ∃ t ∈ Set.Icc w.S.sunBirth w.S.now,
    inner ℝ (w.actual.bvel j t) (w.S.perturb w.actual j t) < 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English says what `Result` says. `Result` claims there is a body that shapes the outer orbits, and that at some time in [sunBirth, now] ⟨v, P⟩ < 0. P is the known field plus the direct and indirect pull of the other unseen bodies. The English wording "the body" fits because the hypothesis already makes the shaping body unique. One line goes a little further than `Result`: "So the Sun alone cannot capture a primordial black hole." That reads as a gloss on the result, not a separate claim, so I am not counting it against the match.
- **FROM_WILD.** The proof uses only one part of the hypothesis: the `Captured` clause, meaning the two-body Kepler energy goes from positive to negative. Add Newton's law and the no-collision assumption from the modelling, and the rest is standard maths: E = |v|²/2 − μ/|x| changes at rate ⟨v, P⟩, and the mean value theorem finishes it. None of the wild content is used. Black-hole status, primordial formation, the few-Earth-mass range and the clustering of the outer orbits are all decorative. The result holds for any captured body of any kind, such as a free-floating planet or a rock. It is the textbook fact that a pure two-body interaction cannot capture anything, because the Kepler energy stays constant unless something else adds or removes energy. The `needs` example with the empty World only shows that some captured body is required, not that the black-hole hypothesis matters.
- **NOVELTY.** This is known. Textbook celestial mechanics already states it, and so does the PBH-capture literature. Lehmann et al. (2022) list the energy sinks needed for capture: gravitational-wave emission, a third body, or dissipation. Scholtz and Unwin's own paper on capture rates (PRL 2020) relies on energy exchange with a third body. A 2026 paper on stars capturing PBHs again requires planet-mediated three-body capture.
- **Search:** "two-body capture impossible energy conservation third body dissipation needed capture Planet Nine primordial black hole capture".
- **Verdict:** not worth keeping. It is a known energy-conservation fact presented as a result about Planet Nine.

Sources:
- [Capture of primordial black holes in extrasolar systems (arXiv:2205.09756)](https://arxiv.org/pdf/2205.09756)
- [The Life and Death of Stars That Capture Primordial Black Holes (arXiv:2606.02700)](https://arxiv.org/pdf/2606.02700)
- [Scholtz & Unwin, PRL 125, 051103](https://doi.org/10.1103/physrevlett.125.051103)
- [ora.ox.ac.uk record](https://ora.ox.ac.uk/objects/uuid:c17c7d47-cbcb-4fc6-87d6-c9b9f5ef64bd/files/r3x816n36j)
