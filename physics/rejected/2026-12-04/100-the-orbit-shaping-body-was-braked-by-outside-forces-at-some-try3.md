# The orbit-shaping body was braked by outside forces at some moment after the Sun formed

- Hypothesis: #100 Planet Nine is a primordial black hole ([file](../../hypotheses/100-planet-nine-is-a-primordial-black-hole.md), [Lean](../../formal/H100.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [100-the-orbit-shaping-body-was-braked-by-outside-forces-at-some-try3.lean](100-the-orbit-shaping-body-was-braked-by-outside-forces-at-some-try3.lean)

## Result

Take any Solar System in which the hypothesis holds. Let j be the body that shapes the outer orbits. At some time t between the Sun's birth and today, the forces on j that do not come from the Sun did negative work on it:

⟨v_j(t), P_j(t)⟩ < 0

Here P_j is j's heliocentric acceleration with the Keplerian term −G(M_⊙ + m_j) x/|x|³ removed. It is the sum of:
- the field of the known planets, stars and the Galaxy;
- the direct and indirect pull of every other unseen body.

So the Sun alone could not have captured the body. The two-body Sun–body problem conserves the two-body energy. Since the body went from unbound to bound, some third party must have braked it, and that braking happened after the Sun was born.

## How it follows from the hypothesis

1. **Pick the body and the capture times.** The hypothesis gives a body j with `Shapes w j` and `Captured w j`. Capture gives times s < t_c in [sunBirth, now] with E(s) > 0 and E(t_c) < 0. Here E is the two-body energy ‖v‖²/2 − G(M_⊙+m_j)/‖x‖ (`bodyEnergy`).
2. **Split the acceleration** (`acc_eq`). Under `bodies_obey`, j's acceleration is `testAcc (univ.erase j) − G m_j pull x`. Expanding `testAcc` shows this equals −(G(M_⊙+m_j))·pull x + P_j (`perturb`).
3. **The body never touches the Sun.** On [s, t_c] the body is outside `occupied t`, and the Sun sits at 0 inside that set, so x_j(t) ≠ 0.
4. **Energy derivative** (`energy_deriv`). With ẋ = v and v̇ = −μ x/‖x‖³ + P:
   - d‖v‖²/dt = 2⟨v, v̇⟩.
   - d‖x‖/dt comes from √(‖x‖²), and then d(‖x‖⁻¹)/dt from the inverse rule.
   - The Kepler term cancels exactly, leaving dE/dt = ⟨v, P⟩.
5. **Mean value theorem.** E is differentiable, so continuous, on [s, t_c]. So there is c in (s, t_c) with ⟨v(c), P(c)⟩ = (E(t_c) − E(s))/(t_c − s). The numerator is negative and the denominator positive, so the power is negative. Also c lies in [sunBirth, now].

## Why the hypothesis is needed

`needs` uses a valid World with one unseen body. It sits at rest at distance 1 from the Sun, held there by a constant outside field that exactly balances the Sun's pull and its own reflex term. Its velocity is always zero, so the outside forces never do negative work on it, and `Result` fails. What forces the braking in `main` is the capture claim: that the body was once unbound and is now bound. Without it, a body can sit on any orbit, or at rest, and never be braked.

```lean
/-- Acceleration on unseen body `j` beyond its two-body Kepler pull toward the Sun:
known planets, stars and Galaxy, plus direct and indirect pull of the other unseen bodies. -/
def perturb (w : World) (j : Fin w.S.k) (t : ℝ) : E3 :=
  w.S.known t (w.actual.bpos j t) +
    ∑ i ∈ Finset.univ.erase j, (w.S.G * w.S.mass i) •
      (pull (w.actual.bpos i t - w.actual.bpos j t) - pull (w.actual.bpos i t))

/-- Some body shapes the outer orbits, and at some moment after the Sun's birth the
non-Keplerian forces on it did negative work (they braked it). -/
def Result (w : World) : Prop :=
  ∃ j : Fin w.S.k, Shapes w j ∧ ∃ t ∈ Set.Icc w.S.sunBirth w.S.now,
    inner ℝ (w.actual.bvel j t) (perturb w j t) < 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches the Lean. `Result` says there is a body j with `Shapes w j` and a time t in [sunBirth, now] where ⟨v_j, perturb⟩ < 0. Here `perturb` is j's heliocentric acceleration with the two-body Kepler term −G(M☉+m_j)x/|x|³ removed. Two small points:
  - "Forces that do not come from the Sun" is only true as far as the model allows. `known` can contain anything; the witness's known field even includes a Sun-like term `wM • pull z`.
  - "So the Sun alone could not have captured the body" is commentary, not part of the formal claim.
  Neither point overstates the theorem.
- **From the wild part.** No. The proof uses only `Captured` (two-body energy goes from positive to negative) plus the Newtonian equations of motion in `bodies_obey`. From those, dE/dt = ⟨v, P⟩, and the mean value theorem gives a time when the power is negative.
  - The black hole, primordial and few-Earth-mass parts are never used.
  - `Shapes` and uniqueness only pick out j. They are not used in the argument.
  - The result holds the same way for any captured planet, rock or star.
  - The whole content is a textbook fact: in the two-body problem, energy is conserved, so a body cannot go from unbound to bound without a third body or some dissipation. This is the standard reason capture models for free-floating planets, including the one for Planet Nine, need help from a birth cluster or another star.
  - The `needs` counterexample only shows that `Captured` is the load-bearing assumption. That assumption is the ordinary kinematic part of the hypothesis, not the wild part.
  - So the theorem is known physics applied to a modelling assumption, with the PBH claim along for decoration.
- **Novelty.** Known. Two-body capture is impossible by energy conservation (standard celestial mechanics, Chazy-type results). Scholtz & Unwin (PRL 125, 051103) already treat PBH capture as the same kind of event as capturing a free-floating planet.
  - Searched for: "Planet Nine capture requires third body two-body capture impossible primordial black hole captured". It turned up the Scholtz–Unwin paper and abstract, which say capturing a PBH is about as likely as capturing a free-floating planet. The no-two-body-capture point comes from general knowledge; the search did not confirm it directly.
- **Verdict.** Not worth keeping. This is a correct but generic lemma about energy and capture, and nothing in it is specific to black holes.

Sources:
- [arXiv:1909.11090](https://arxiv.org/abs/1909.11090v1)
- [ar5iv full text](https://ar5iv.arxiv.org/html/1909.11090)
- [PRL 125, 051103 (ADS)](https://ui.adsabs.harvard.edu/abs/2020PhRvL.125e1103S)
- [doi.org/10.1103/physrevlett.125.051103](https://doi.org/10.1103/physrevlett.125.051103)
- [PBH review, arXiv:2610.10750](https://arxiv.org/pdf/2610.10750)
