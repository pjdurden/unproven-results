# The body now beyond Neptune lost orbital energy to forces other than the Sun's

- Hypothesis: #100 Planet Nine is a primordial black hole ([file](../../hypotheses/100-planet-nine-is-a-primordial-black-hole.md), [Lean](../../formal/H100.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [100-the-body-now-beyond-neptune-lost-orbital-energy-to-forces-ot-try2.lean](100-the-body-now-beyond-neptune-lost-orbital-energy-to-forces-ot-try2.lean)

## Result

Assume the hypothesis holds. Then the unseen body is beyond Neptune today. Also, at some moment strictly between the Sun's birth and now, the forces on it other than the Sun's gravity did negative work on it. These forces are the known planets, stars and Galaxy, plus any other unseen bodies.

In formulas, write x(t) and v(t) for the body's position and velocity, and P(t) for its non-solar acceleration (direct and indirect terms). Then ⟨v(t), P(t)⟩ < 0 for some t in (t_birth, t_now).

Physically, the Sun and the body alone cannot capture anything, because their two-body orbital energy is conserved. So a capture requires a third party to take energy away from the black hole at some point.

## How it follows from the hypothesis

1. From `Captured`, take the times s < t_c. The two-body energy E = |v|²/2 − G(M_⊙+m)/|x| is positive at s and negative at t_c. The body is beyond Neptune at every time in [t_c, now], so it is beyond Neptune now.
2. From `bodies_obey`, at every time in [t_birth, now] the body is not at the Sun's position. So x ≠ 0, x has derivative v, and v has derivative a = testAcc − G m·pull(x).
3. The equation of motion can be rewritten as a = P − G(M_⊙+m)·x/|x|³, where P is the non-solar acceleration (`Setting.perturb`).
4. To differentiate E, use (|v|²)' = 2⟨v,a⟩ and |x| = √(|x|²) with (|x|²)' = 2⟨x,v⟩, then the inverse rule. This gives E' = ⟨v,a⟩ + μ⟨x,v⟩/|x|³. Substituting step 3, the Kepler terms cancel and E' = ⟨v,P⟩ (`energy_hasDerivAt`, `body_energy_deriv`).
5. The mean value theorem on [s, t_c] gives a time c with ⟨v(c),P(c)⟩ = (E(t_c) − E(s))/(t_c − s), which is negative. Since t_birth ≤ s < c < t_c ≤ now, the time c lies strictly inside (t_birth, now).

## Why the hypothesis is needed

The counterexample world has one unseen body at rest at distance 1 from the Sun, with Neptune at distance 1/2. A known external field 2·x/|x|³ exactly cancels the Sun's pull on the body. This world satisfies every physical axiom, and its body is beyond Neptune, but its velocity is always zero. So no force ever does work on it, and `Result` fails. The energy loss in `Result` comes from the capture clause of the hypothesis, through energy conservation.

```lean
/-- Acceleration of unseen body `j` due to everything except the Sun: the known field and
the other unseen bodies (direct and indirect terms). -/
def Setting.perturb (S : Setting) (h : History S.k S.n) (j : Fin S.k) (t : ℝ) : E3 :=
  S.known t (h.bpos j t) +
    ∑ i ∈ Finset.univ.erase j,
      (S.G * S.mass i) • (pull (h.bpos i t - h.bpos j t) - pull (h.bpos i t))

/-- Some unseen body lies beyond Neptune now, and at some moment between the Sun's birth and
now the non-solar forces did negative work on it. -/
def Result (w : World) : Prop :=
  ∃ j : Fin w.S.k, w.S.neptune < ‖w.actual.bpos j w.S.now‖ ∧
    ∃ t, w.S.sunBirth < t ∧ t < w.S.now ∧
      inner ℝ (w.actual.bvel j t) (w.S.perturb w.actual j t) < 0
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** In the English, "the unseen body is beyond Neptune today" refers to the body the hypothesis singles out: the unique one shaping the orbits, which is also the captured primordial black hole. `Result` only says `∃ j : Fin w.S.k`, meaning *some* unseen body is beyond Neptune and lost energy. It never ties that j to the j in the hypothesis. The proof happens to use the same body, but the statement doesn't record it, so the English claims more than `Result` says. There is a second, smaller issue. "Lost orbital energy" means the two-body energy built from G(M⊙+m), while `perturb` includes indirect terms. That part is consistent with the proof, but the English overstates the link to physical work by "forces".
- **From the wild part.** `Result` uses only `Captured`: the two-body energy is positive at one time and negative at a later one. The rest is standard mechanics. dE/dt = ⟨v, P⟩ follows from the modelling equations, and the mean value theorem finishes the proof. None of the wild part is used: `IsBlackHole`, `IsPrimordial`, `FewEarthMasses`, `Shapes` and uniqueness. The same theorem holds for any captured body, whether a planet, a comet or a rock. Even `Captured` is a modelling clause that was added in, not the black-hole claim. The counterexample world only shows that `Captured` is needed. It does not show that the primordial-black-hole content is needed. The hypothesis is used in a decorative way.
- **Novelty.** "Two-body gravity can't capture anything; a third body or dissipation has to remove the energy" is textbook. It is the basis of Jacobi capture and the classical results of Chazy. It is stated explicitly for PBH capture by stars, and for capture of interstellar objects with Jupiter extracting the energy (Napier, Adams & Batygin 2021). Work on Planet Nine's capture already assumes the energy goes to third parties in the birth cluster.
- **Sources:**
  - [arXiv 2606.02700, PBH capture by stars: two-body capture is impossible](https://arxiv.org/pdf/2606.02700)
  - [Oxford ORA, Jacobi capture needs energy dissipation near pericentre](https://ora.ox.ac.uk/objects/uuid:c17c7d47-cbcb-4fc6-87d6-c9b9f5ef64bd/files/r3x816n36j)
  - [arXiv 1709.00418, Planet Nine capture in the birth cluster](https://export.arxiv.org/pdf/1709.00418)
  - [arXiv 1111.3755, capture in the restricted four-body problem](https://arxiv.org/pdf/1111.3755)
- **Verdict.** Not worth keeping. It's a correct but trivial energy-conservation lemma attached to a black-hole hypothesis it never uses.
