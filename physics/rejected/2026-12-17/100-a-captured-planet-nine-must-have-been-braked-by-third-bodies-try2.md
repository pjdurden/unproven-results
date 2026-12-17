# A captured Planet Nine must have been braked by third bodies

- Hypothesis: #100 Planet Nine is a primordial black hole ([file](../../hypotheses/100-planet-nine-is-a-primordial-black-hole.md), [Lean](../../formal/H100.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [100-a-captured-planet-nine-must-have-been-braked-by-third-bodies-try2.lean](100-a-captured-planet-nine-must-have-been-braked-by-third-bodies-try2.lean)

## Result
For any World where the hypothesis holds, there is an unseen body and a moment between the Sun's birth and now at which the pull on that body did negative work on its heliocentric motion. This pull comes from the known planets, the stars, the Galaxy and the other unseen bodies, so it excludes the Sun's own two-body pull. In symbols, write v for the body's heliocentric velocity and P for its acceleration beyond the two-body Kepler term −G(M☉+m) x/|x|³. Then ⟨v, P⟩ < 0 at that moment.

So a captured primordial black hole cannot have been caught by the Sun alone. Its relative two-body orbital energy has to be drained by an outside agent, and the result says exactly when the draining happened (at some moment in the window) and its sign.

## How it follows from the hypothesis
1. `acc_split`: the equation of motion for body j in `BodiesObey` splits into two parts. One is the Kepler term −G(M☉+m_j)·pull(x), which includes the indirect term from the body's own pull on the Sun. The other is the perturbation P (`perturb`), made of the known field and the direct and indirect pulls of the other unseen bodies.
2. `energy_deriv`: at any point where the body is not at the Sun, the two-body energy E = |v|²/2 − μ/|x| is differentiable along the motion with derivative ⟨v, a + μ·pull(x)⟩. The proof chains the derivative of |·|², a square root to get |x|, and the quotient rule, then uses ⟨v, x⟩/|x|³ = ⟨v, pull x⟩.
3. In `main`: on [sunBirth, now] the body never sits at the Sun, because 0 lies in the occupied set and the body avoids that set. Steps 1 and 2 then give E′(t) = ⟨v(t), P(t)⟩.
4. `Captured` gives times s < t_c in that window with E(s) > 0 and E(t_c) < 0. E is continuous on [s, t_c], so the mean value theorem gives a time c in (s, t_c) with ⟨v(c), P(c)⟩ = (E(t_c) − E(s))/(t_c − s), and this is negative.

## Why the hypothesis is needed
In `needs`, the World `nW` has one unseen body resting at distance 1 from the Sun. A constant known field exactly balances the Sun's pull, so the body obeys Newton's law with zero velocity. The work ⟨v, P⟩ is then zero at every moment and Result fails. What forces a moment of negative work is the capture clause, the change from unbound to bound.

```lean
/-- Acceleration of unseen body `j` beyond the two-body pull of the Sun: the known field plus the
direct and indirect pulls of the other unseen bodies. -/
def perturb (S : Setting) (h : History S.k S.n) (j : Fin S.k) (t : ℝ) : E3 :=
  S.known t (h.bpos j t) +
    ∑ i ∈ Finset.univ.erase j,
      (S.G * S.mass i) • (pull (h.bpos i t - h.bpos j t) - pull (h.bpos i t))

/-- At some moment after the Sun's birth, the perturbing pull on some unseen body does negative
work on its heliocentric motion. -/
def Result (w : World) : Prop :=
  ∃ j : Fin w.S.k, ∃ t : ℝ, w.S.sunBirth ≤ t ∧ t ≤ w.S.now ∧
    inner ℝ (w.actual.bvel j t) (perturb w.S w.actual j t) < 0
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The "## Result" paragraph states Result correctly: there is some unseen body j and some time t in [sunBirth, now] with ⟨v, P⟩ < 0, where P is the known field plus the other unseen bodies' direct and indirect pulls. The surrounding text claims more than that, though:
  - It says "the result says exactly when the draining happened." Result is only an existence statement. It does not say when the negative work happened.
  - The title talks about "Planet Nine" and the conclusion says "a captured primordial black hole cannot have been caught by the Sun alone." Result is about *some* unseen body, not the shaping body. It says nothing about black holes or primordial origin.
  - "Its relative two-body orbital energy has to be drained" describes a net drain over time. Result only gives one instant where the power is negative.
- **FROM_WILD:** The proof uses only the `Captured` clause, meaning positive two-body energy at time s and negative energy at a later time t_c. It combines that with the definition of two-body energy, the fact that dE/dt = ⟨v, P⟩ under the Newtonian equations of motion, and the mean value theorem. These parts of the hypothesis are never used:
  - `IsBlackHole` (radius within the Schwarzschild radius)
  - `IsPrimordial`
  - `FewEarthMasses`
  - `Shapes` and its uniqueness clause (the orbital clustering)

  The theorem holds for any body in the model that goes from unbound to bound, whether a rock, a planet or a black hole. It is a textbook fact: the Kepler energy is conserved in the two-body problem, so capture requires a third body or dissipation. The black-hole part of the hypothesis plays no role, and the `needs` counterexample only shows that capture itself is needed.
- **NOVELTY:** This is the classical "no capture in the two-body problem" argument from energy conservation. The capture literature on primordial black holes takes for granted that capture needs a third body or dissipation. A 2026 preprint on stars capturing primordial black holes says a black hole and a star alone cannot be permanently captured without dissipation or a third body ([arXiv:2606.02700](https://arxiv.org/pdf/2606.02700)). A 2022 paper treats capture through few-body encounters ([arXiv:2205.09756](https://ar5iv.arxiv.org/html/2205.09756)). Scholtz and Unwin's PRL treats Planet Nine capture as the same problem as capturing a free-floating planet ([PRL 125, 051103](https://doi.org/10.1103/physrevlett.125.051103)). Related: [arXiv:2301.13471](https://pdf.arxiv.org/pdf/2301.13471), [arXiv:2303.05200](https://web3.arxiv.org/pdf/2303.05200), and an informal [Physics Forums thread](https://www.physicsforums.com/threads/capture-in-a-2-body-system-not.923236/). I did not find a source that applies the two-body argument to Planet Nine as a primordial black hole by name, but the result itself is standard.
- **Verdict:** Not worth keeping. It is a standard mechanics result tied to the Planet Nine hypothesis in name only, and the accompanying text overstates what it shows.
