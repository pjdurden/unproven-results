# A captured Planet Nine needed outside forces that took orbital energy from it

- Hypothesis: #100 Planet Nine is a primordial black hole ([file](../../hypotheses/100-planet-nine-is-a-primordial-black-hole.md), [Lean](../../formal/H100.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [100-a-captured-planet-nine-needed-outside-forces-that-took-orbit-try2.lean](100-a-captured-planet-nine-needed-outside-forces-that-took-orbit-try2.lean)

## Result
Take any body that shapes the outer orbits, meaning the distant orbits are clustered now and would not be clustered if that body were removed. At some instant strictly between the Sun's birth and now, the forces on that body other than the Sun did negative work on it. These forces are the known planets, the stars, the Galaxy, and the other unseen bodies, with their indirect terms included. In symbols, the power ⟨v_j, F_ext⟩ was below zero at that instant.

The energy used here is the two-body Sun–body energy with μ = G(M_sun + m_j). The Sun alone conserves this energy exactly. So the result says Planet Nine could not have been captured by the Sun acting alone. Some third agent, such as the birth cluster, a passing star, the giant planets or the Galactic tide, must have drained its energy at a definite moment.

## How it follows from the hypothesis
1. **Uniqueness.** The hypothesis says one body j₀ shapes the orbits and every shaping body equals j₀. So any shaping body j is j₀, and j inherits `Captured`.
2. **Capture.** `Captured` gives times s < t_c with sunBirth ≤ s and t_c ≤ now. The energy E(s) is positive and E(t_c) is negative.
3. **Equation of motion.** On [sunBirth, now] the body obeys Newton's law (`bodies_obey`). Its position is never 0, because the Sun's place is occupied. Its acceleration can be rewritten as F_ext − G(M_sun + m_j)·x/|x|³. This is the lemma `accel_eq`, proved with `module`.
4. **Energy derivative** (lemma `energy_hasDeriv`). With that acceleration, E(t) = |v|²/2 − μ/|x| has derivative ⟨v, F_ext⟩. The Kepler term cancels exactly. The proof:
   - takes |x| = √(|x|²);
   - differentiates |v|² and |x|² with `HasDerivAt.norm_sq`;
   - applies `HasDerivAt.sqrt` and `HasDerivAt.inv`;
   - expands the inner products and finishes with `ring`.
5. **Mean value theorem.** Applied to E on [s, t_c], it gives c ∈ (s, t_c) where the power equals (E(t_c) − E(s))/(t_c − s). That value is negative over positive, so it is negative. Also c lies in (sunBirth, now).

## Why the hypothesis is needed
The world `wW2` has the same toy Solar System as the satisfiability witness, with one change: the Sun is born at time 0 instead of −1. From time 0 on, the unseen body sits at rest at distance 1. The distant body's dynamics are unchanged. So the body still shapes the orbits: they are clustered with it, and deleting it makes the orbit circular, which is unclustered. But the body's velocity is zero throughout (sunBirth, now), so the external power is identically 0 and Result fails.

In this world the body is never captured. That shows the conclusion comes from the capture claim, carried by uniqueness to every shaping body, and not from the shaping alone.

```lean
/-- Force per unit mass on unseen body `j` from everything except the Sun:
known bodies, stars, Galaxy, and the other unseen bodies (direct and indirect terms). -/
def extForce (w : World) (j : Fin w.S.k) (t : ℝ) : E3 :=
  w.S.known t (w.actual.bpos j t) +
    ∑ i ∈ Finset.univ.erase j, (w.S.G * w.S.mass i) •
      (pull (w.actual.bpos i t - w.actual.bpos j t) - pull (w.actual.bpos i t))

/-- Power delivered to body `j` by the non-solar forces. -/
def extPower (w : World) (j : Fin w.S.k) (t : ℝ) : ℝ :=
  inner ℝ (w.actual.bvel j t) (extForce w j t)

/-- Every body that shapes the outer orbits lost orbital energy to non-solar forces
at some instant after the Sun's birth. -/
def Result (w : World) : Prop :=
  ∀ j, Shapes w j → ∃ t ∈ Set.Ioo w.S.sunBirth w.S.now, extPower w j t < 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **Match.** The English statement fits Result. For every body that shapes the outer orbits, there is a time t in (sunBirth, now) when the power from non-solar forces, ⟨v_j, F_ext⟩, is negative. The English correctly says the indirect terms are part of F_ext. The line "the Sun alone could not capture it" is commentary that explains the result. It does not claim anything beyond Result.

**From the wild part: no.** The proof uses only these pieces:
- the uniqueness clause, to carry `Captured` over to any body that shapes the orbits;
- `Captured` itself: the two-body energy goes from positive to negative;
- Newton's law, from the modelling setup;
- the textbook fact that the Sun–body two-body energy is conserved in pure Kepler motion, so dE/dt = ⟨v, F_ext⟩;
- the mean value theorem.

The parts of the hypothesis that are actually wild are never used: `IsBlackHole`, `IsPrimordial`, `FewEarthMasses`, the radius, the formation time and c. The result holds just as well for any captured body, whether an ice giant, a rogue planet or a rock. So it is really "energy going from positive to negative implies a negative derivative somewhere." That follows from the definition of `Captured` plus basic mechanics, not from the claim that Planet Nine is a primordial black hole. The counterexample `wW2` only shows that the capture clause is needed, and capture is the part of the proposal that is not new.

**Novelty: known.** Two facts are old and standard: a two-body hyperbolic encounter cannot become bound, and capture needs a third agent to take away energy (time-reversibility of Kepler motion). Planet Nine capture studies all rely on that third agent:
- Mustill et al. (2016) use stellar flybys in the birth cluster.
- Siraj & Loeb (2020) use a binary companion.
- Parker et al. (2017) run N-body simulations of capturing free-floating planets in the birth cluster.

Verdict: discard. The result is a trivial consequence of how capture is defined, it does not depend on the black-hole hypothesis, and the physics is well known.

Sources:
- [Mustill et al. 2016, NASA NTRS](https://ntrs.nasa.gov/citations/20230001210)
- [Siraj & Loeb 2020, ApJL](https://iopscience.iop.org/article/10.3847/2041-8213/abac66)
- [Siraj & Loeb, arXiv:2007.10339](https://www.arxiv.org/pdf/2007.10339)
- [Parker et al. 2017, White Rose eprint](https://eprints.whiterose.ac.uk/122603/1/slx141.pdf)
- [arXiv:1603.07247](https://arxiv.org/pdf/1603.07247v2)
