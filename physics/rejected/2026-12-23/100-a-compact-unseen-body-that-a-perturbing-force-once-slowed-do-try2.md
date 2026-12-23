# A compact unseen body that a perturbing force once slowed down

- Hypothesis: #100 Planet Nine is a primordial black hole ([file](../../hypotheses/100-planet-nine-is-a-primordial-black-hole.md), [Lean](../../formal/H100.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [100-a-compact-unseen-body-that-a-perturbing-force-once-slowed-do-try2.lean](100-a-compact-unseen-body-that-a-perturbing-force-once-slowed-do-try2.lean)

## Result

Assume the hypothesis. Then there is an unseen body j with two properties:

1. **It is compact.** Its radius R satisfies R·c² ≤ 40·G·M⊕.
2. **A perturbing force once took energy from it.** At some moment t between the birth of the Sun and the present, the non-solar force on it worked against its motion. The perturbing acceleration P is the known field plus the pulls (direct and indirect terms) of the other unseen bodies. At time t its power on the body is negative: ⟨v, P⟩ < 0, where v is the body's heliocentric velocity.

So the Sun alone cannot capture a primordial black hole. A capture needs an outside force that removes orbital energy, at some definite moment during the capture.

## How it follows from the hypothesis

1. Take the body j given by the hypothesis.
   - It is a black hole, so R ≤ 2Gm/c².
   - It has a few Earth masses, so m ≤ 20 M⊕.
   - Multiplying by c² > 0 and combining the two gives R·c² ≤ 40·G·M⊕.
2. The body obeys Newton's law on [sunBirth, now]. Its acceleration a satisfies a + G(M+m)·x/|x|³ = P (lemma `perturb_eq`). In other words, the solar part of the two-body problem separates cleanly from the perturbation.
3. Let E = |v|²/2 − G(M+m)/|x| be the two-body energy. Along any motion with x ≠ 0 it has time derivative ⟨v, a⟩ + G(M+m)⟨v, x/|x|³⟩ (lemma `energy_hasDerivAt`). This uses the derivatives of |x|², of the square root and of the inverse. By step 2 the solar terms cancel, so dE/dt = ⟨v, P⟩.
4. The capture clause gives times s < t_c in [sunBirth, now] with E(s) > 0 > E(t_c). The mean value theorem then gives some t in (s, t_c) with ⟨v, P⟩(t) = (E(t_c) − E(s))/(t_c − s) < 0.

## Why the hypothesis is needed

`needs` uses a world with one unseen body and no claim of capture. The body sits at rest at distance 1 from the Sun. A uniform known field exactly balances the solar pull on it, so it really obeys Newton's law. Its velocity is always zero, so ⟨v, P⟩ = 0 at every time and the Result fails.

The capture clause is what forces a sign change in E. The black-hole and mass clauses are what give the size bound.

```lean
/-- Non-solar heliocentric acceleration felt by unseen body `j`: the known field plus the
direct and indirect pulls of the other unseen bodies. -/
def Setting.perturb (S : Setting) (h : History S.k S.n) (j : Fin S.k) (t : ℝ) : E3 :=
  S.known t (h.bpos j t) +
    ∑ i ∈ Finset.univ.erase j,
      (S.G * S.mass i) • (pull (h.bpos i t - h.bpos j t) - pull (h.bpos i t))

/-- Some unseen body is compact (radius at most `40 G M_earth / c^2`), and at some moment
between the birth of the Sun and the present the non-solar forces on it did negative work
(their power on the body was negative). -/
def Result (w : World) : Prop :=
  ∃ j : Fin w.S.k,
    w.S.radius j * w.S.c ^ 2 ≤ 40 * w.S.G * w.S.earthMass ∧
    ∃ t, w.S.sunBirth ≤ t ∧ t ≤ w.S.now ∧
      inner ℝ (w.actual.bvel j t) (w.S.perturb w.actual j t) < 0
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH is NO.** The two numbered claims do match the Lean `Result`: (1) R·c² ≤ 40·G·M⊕, and (2) some t in [sunBirth, now] with ⟨v, P⟩ < 0, where P is the known field plus the direct and indirect pulls of the other unseen bodies. But the English goes further than the Lean in two places:
  - The title says the body was "slowed down." Negative ⟨v, P⟩ means the two-body energy |v|²/2 − G(M+m)/|x| dropped. It does not mean the speed dropped: the solar pull still acts, so |v| can rise at that same moment.
  - "So the Sun alone cannot capture a primordial black hole … at some definite moment during the capture" is a physics conclusion. `Result` does not state it. The Lean only says that some unseen body had negative perturbing power at some time; it does not tie that time to a capture.
- **FROM_WILD is NO.** Nothing in the proof depends on the wild part of the hypothesis.
  - **Part 2 (negative power).** This comes only from the `Captured` clause plus the Newtonian modelling. The two-body energy changes at rate ⟨v, P⟩. Energy goes from E > 0 to E < 0, so the mean value theorem gives a time where ⟨v, P⟩ < 0. That is the textbook fact that gravitational capture in the two-body problem is impossible without dissipation or a third body. It holds equally for a captured rock, a free-floating planet or a black hole. The clauses that make the hypothesis wild play no part here: `IsPrimordial` (formed before radEnd) is never used, and neither are `Shapes`, uniqueness or the clustering.
  - **Part 1 (compactness).** This is two inequalities multiplied together: R ≤ 2Gm/c² and m ≤ 20 M⊕ give R·c² ≤ 40 G M⊕. That is arithmetic on definitions and says nothing new.
  - So the "black hole" part only sets a size cutoff, "primordial" does nothing, and "capture" brings in a well-known theorem. The result is a special case of standard celestial mechanics with the hypothesis's labels attached.
- **NOVELTY is KNOWN.** The search turned up:
  - Literature saying that a PBH and a star alone cannot form a bound orbit, because the energy at infinity is conserved without dissipation, so capture needs a three-body slingshot with a planet ([arXiv 2606.02700](https://arxiv.org/pdf/2606.02700)).
  - Work on the PBH capture energy-loss budget ([arXiv 2205.09756](https://arxiv.org/pdf/2205.09756), [arXiv 2303.05200](https://web3.arxiv.org/pdf/2303.05200)).
  - Scholtz & Unwin explicitly treat Planet Nine as captured, by analogy with free-floating planet capture ([PRL 125, 051103](https://ui.adsabs.harvard.edu/abs/2020PhRvL.125e1103S)).
  - The compactness bound is just the Schwarzschild radius r_s = 2Gm/c² at m ≤ 20 M⊕, which works out to about 18 cm.
- **Verdict:** don't keep it. The result is a decorated restatement of "a capture needs energy loss" plus the definition of the Schwarzschild radius, and the English overstates it ("slowed down," "the Sun alone cannot capture").

Sources:
- [arXiv 2606.02700 – Life and Death of Stars That Capture PBHs](https://arxiv.org/pdf/2606.02700)
- [arXiv 2205.09756 – Capture of PBHs in extrasolar systems](https://arxiv.org/pdf/2205.09756)
- [arXiv 2303.05200 – Eroshenko](https://web3.arxiv.org/pdf/2303.05200)
- [Scholtz & Unwin, PRL 2020](https://ui.adsabs.harvard.edu/abs/2020PhRvL.125e1103S)
