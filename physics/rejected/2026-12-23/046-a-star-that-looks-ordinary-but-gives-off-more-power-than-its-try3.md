# A star that looks ordinary but gives off more power than its own nuclear and thermal sources supply, with the excess capped by its Eddington luminosity

- Hypothesis: #46 Some stars have black holes in their cores ([file](../../hypotheses/046-some-stars-have-black-holes-in-their-cores.md), [Lean](../../formal/H046.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [046-a-star-that-looks-ordinary-but-gives-off-more-power-than-its-try3.lean](046-a-star-that-looks-ordinary-but-gives-off-more-power-than-its-try3.lean)

## Result
In some world satisfying the hypothesis, there is a star and a moment in its life with three properties:

1. Its radius and luminosity both match the main sequence relations for its mass, within the observational scatter. It looks ordinary.
2. Its nuclear power plus the power released from its thermal and gravitational reservoir add up to strictly less than its surface luminosity. The star radiates more than its own energy sources supply.
3. The luminosity excess L − (Lnuc + Lgrav) is strictly smaller than nH × 4πGcM/κ. Here M is the star's current mass and 4πGcM/κ is the Eddington luminosity of a body of that mass.

So the hypothesis predicts that, at some moment, a normal-looking star has an energy-budget anomaly. The anomaly must be positive, and it must stay below a cap set only by the star's own mass and opacity and by the number of holes.

## How it follows from the hypothesis
1. Unpack the hypothesis. It gives a star s, a hole b and a time t in [birth, stop]. At t the star looks ordinary, and the hole's accretion power is positive: 0 < Lacc(b,t).
2. Capture at birth gives a time tc ≤ birth after which the hole stays in the core until stop. Since birth ≤ t, the hole is in the core at t.
3. Every accretion power eff·acc·c² is nonnegative, so every term in the energy-balance sum is nonnegative. The sum is therefore at least its b-term, which is Lacc(b,t) > 0. Energy balance then gives Lnuc + Lgrav < L.
4. Take any hole b' in the core at t. The Eddington limit gives Lacc(b',t) ≤ 4πGc·m(b',t)/κ. The hole is lighter than the star (m < M), and 4πGc/κ is positive, so Lacc(b',t) < 4πGcM/κ. A hole outside the core contributes 0, which is also below 4πGcM/κ because M > 0.
5. So every term of the sum is at most 4πGcM/κ, and the b-term is strictly below it. Summing over all nH holes, the excess, which by energy balance equals the sum, is strictly less than nH·4πGcM/κ.

## Why the hypothesis is needed
In the toy world `demoW 0` the hole does not accrete. There, L = Lnuc + Lgrav at every moment, so no star ever radiates more than its own sources supply, and the Result fails. Every modelling assumption holds in that world. The excess comes only from a hole in the core that is accreting while the star looks ordinary, which is the wild content. The cap comes from the Eddington limit and the hole being lighter than the star, applied to that same hole.

```lean
/-- Eddington luminosity of a body of mass `M` in stellar gas of opacity `kappa`. -/
def eddLum (D : StellarData) (M : ℝ) : ℝ := 4 * Real.pi * D.G * D.c * M / D.kappa

/-- Some star, at some moment of its stellar phase, looks like an ordinary main sequence
star, yet radiates strictly more than its nuclear and thermal sources supply, and the excess
is below `nH` times the Eddington luminosity of the star's own mass. -/
def Result (w : World) : Prop :=
  ∃ (s : Fin w.D.nS) (t : ℝ), t ∈ Set.Icc (w.D.birth s) (w.D.stop s) ∧
    w.D.OrdinaryLooking s t ∧
    w.D.Lnuc s t + w.D.Lgrav s t < w.D.L s t ∧
    w.D.L s t - (w.D.Lnuc s t + w.D.Lgrav s t) < (w.D.nH : ℝ) * eddLum w.D (w.D.M s t)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH fails on two counts.**
  - **The cap is overstated.** The headline says the excess is "capped by its Eddington luminosity". The Lean `Result` only caps it below `nH × 4πGcM/κ`, which is much weaker. When there are many holes, that bound does not limit the excess in any useful way. Item 3 of the English states the cap correctly, so the English contradicts itself.
  - **The quantifier is wrong.** The English says "In some world satisfying the hypothesis, there is a star…". The theorem is Hypothesis w → Result w for each w, and `Result` is stated for a fixed w. "In some world" is a weaker claim, not the one proved.
- **FROM_WILD fails because the hypothesis is used trivially, as a restatement.**
  - **The excess is the hypothesis restated.** The `energy` axiom defines the excess L − Lnuc − Lgrav as the in-core sum of Lacc. So "excess > 0" just means "some in-core hole has Lacc > 0", which the hypothesis assumes directly.
  - **The wild parts do nothing.** `Primordial` is never used, so a hole formed at any time gives the same result. `CapturedAtBirth` only shows the hole is in the core at t, so "in the core at t" would do just as well. Capture at birth, primordial origin and lifelong accretion play no role.
  - **The cap comes from the axioms alone.** It follows from `eddington` and `m_lt` in every world with nH ≥ 1, with or without the hypothesis. The hypothesis only supplies one hole, so that nH ≥ 1 and the bound is strict.
  - **The control world is circular.** `demoW 0` just turns accretion off. It shows the Result needs Lacc > 0 somewhere, not that it needs the "captured primordial black hole" story.
  - **What the Result really says.** "If a hole in the core accretes, the star emits more than nuclear plus thermal power, by less than nH Eddington luminosities." That is energy bookkeeping, not a prediction you could test.
- **NOVELTY: known.** The physics is the standard Hawking-star picture: accretion luminosity adds to nuclear power and is limited by the Eddington limit. The 2023 paper modelled exactly this in MESA, using a fixed radiative efficiency of 0.08 and the Eddington limit. A 2026 follow-up questions both assumptions. Neither the anomaly nor the cap is new. The formalized version is weaker than what the source paper already models, because it ignores the abnormal evolution and the collapse into sub-solar black holes.
- **Search:** "Hawking stars primordial black hole core accretion luminosity Eddington limit Bellinger Caplan 2023".
- **Verdict:** don't keep. The headline overclaims, and the result is the energy-balance axiom restated, with the wild parts left unused.

Sources:
- [Bellinger et al. 2023, arXiv:2312.07647](https://arxiv.org/abs/2312.07647)
- [Accretion of Primordial Black Holes in Stellar Interiors, arXiv:2606.02726](https://arxiv.org/pdf/2606.02726)
- [Primordial black holes capture by stars and induced collapse to low-mass stellar black holes, arXiv:2205.13003](https://arxiv.org/pdf/2205.13003)
