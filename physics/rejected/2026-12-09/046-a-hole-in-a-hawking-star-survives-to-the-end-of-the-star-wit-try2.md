# A hole in a Hawking star survives to the end of the star with at least the Eddington mass of its past accretion power

- Hypothesis: #46 Some stars have black holes in their cores ([file](../../hypotheses/046-some-stars-have-black-holes-in-their-cores.md), [Lean](../../formal/H046.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [046-a-hole-in-a-hawking-star-survives-to-the-end-of-the-star-wit-try2.lean](046-a-hole-in-a-hawking-star-survives-to-the-end-of-the-star-wit-try2.lean)

## Result
Some star finishes its stellar phase with a black hole inside its core. At some earlier time t in the star's life, accretion onto that hole radiated a positive power L_acc(t). The hole's final mass m(stop) is bounded on both sides:

κ L_acc(t) / (4π G c) ≤ m(stop) < M(stop).

The lower bound is the Eddington mass that matches that past accretion power, and it is strictly positive. The upper bound is the star's own final mass. So a star that was ever partly powered by its captured hole reaches the end of its stellar phase with a black hole seed in its core. The seed's minimum mass is fixed by the brightest accretion episode, and it is still lighter than the whole star.

## How it follows from the hypothesis
1. The Hypothesis gives a star s, a hole b, a capture time tc ≤ birth s with the hole in the core throughout [tc, stop s], and a time t in [birth s, stop s] with L_acc(b, t) > 0.
2. Primordial origin gives formed b ≤ tEarly < onset s < birth s ≤ t. So the hole already exists on an open interval containing the whole stage from t to stop s, and the growth law applies at every point of that stage.
3. The growth law says dm/dt = (1 − eff)·acc ≥ 0 on (formed b, ∞). By the monotonicity theorem for nonnegative derivatives, m is nondecreasing there, so m(t) ≤ m(stop s).
4. Capture means the hole stays in the core for the whole stellar phase. So it is in the core at t, and the Eddington limit applies: L_acc(t) ≤ 4πGc m(t)/κ. Rearranged, this is κ L_acc(t)/(4πGc) ≤ m(t). The left side is positive because L_acc(t) > 0.
5. The hole is also still in the core at stop s, so the rule that a core hole is lighter than its star gives m(stop s) < M(stop s).
6. Steps 3 to 5 together give the stated chain of inequalities.

## Why the hypothesis is needed
In the toy world `demoW 0` every hole has zero accretion. The Eddington mass of any accretion power that actually occurs is then 0, so the strict lower bound fails. The same happens in any world where no captured hole ever powers a star.

The parts of the hypothesis are used as follows:
- Positivity of the bound comes from the claim that the star is partly powered by accretion.
- The fact that the bound survives to the star's death comes from capture lasting the whole stellar phase together with monotone growth.
- Primordial origin puts the formation time strictly before the star's birth, so growth is differentiable over the whole interval used.

```lean
/-- Eddington mass: the smallest hole mass whose Eddington luminosity is `Lum`. -/
def eddMass (D : StellarData) (Lum : ℝ) : ℝ :=
  D.kappa * Lum / (4 * Real.pi * D.G * D.c)

/-- Some star ends its stellar phase with a hole in its core whose mass is at least the
(positive) Eddington mass of an accretion power the hole radiated earlier in the star's life,
and less than the star's final mass. -/
def Result (w : World) : Prop :=
  ∃ (s : Fin w.D.nS) (b : Fin w.D.nH), w.D.InCore s b (w.D.stop s) ∧
    ∃ t : ℝ, t ∈ Set.Icc (w.D.birth s) (w.D.stop s) ∧
      0 < eddMass w.D (w.D.Lacc b t) ∧
      eddMass w.D (w.D.Lacc b t) ≤ w.D.m b (w.D.stop s) ∧
      w.D.m b (w.D.stop s) < w.D.M s (w.D.stop s)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH fails.**
  - The English overclaims. It says the seed's minimum mass is "fixed by the brightest accretion episode," but `Result` only says this for *some* time t, not the time of greatest accretion.
  - The title says "a hole in a Hawking star" and the prose says "captured hole," but `Result` says nothing about the star being a Hawking star, the hole being primordial, or the hole being captured at birth. It only needs any hole sitting in a core at `stop s` that had a positive `Lacc` at some t.
  - "A star that was ever partly powered by its captured hole reaches the end … with a black hole seed" is a universal statement. `Result` is only existential ("some star").
  - Minor: the English says the hole is in the core at t and that `Lacc(t) > 0` "radiated" power from inside the star. `Result` only says `eddMass(Lacc b t) > 0`, which is equivalent to `Lacc > 0` given positive constants, and it doesn't state that the hole was in the core at t.
- **FROM_WILD fails.** `Result` follows directly from the modelling axioms of `World`:
  - The `eddington` axiom rearranged is `eddMass(Lacc) ≤ m(t)`.
  - The `growth` axiom with `acc ≥ 0` and `eff < 1` gives monotone m, so `m(t) ≤ m(stop)`.
  - The `m_lt` axiom gives `m(stop) < M(stop)`.

  The hypothesis is only used to produce *a* hole that sits in a core from t to `stop` with `Lacc(t) > 0`. "Primordial" is decorative. It only supplies `formed b < t`, which `CapturedAtBirth` almost gives on its own (`formed ≤ tc ≤ birth ≤ t`). "Captured at birth" (outside the core at onset, inside by birth) plays no role. "Ordinary-looking" is never used. Any hole that is in a core at both t and `stop` and is accreting at t gives the same conclusion, whatever its origin. So the "wild" content is just being instantiated. The "why the hypothesis is needed" section only shows that *some* accreting core hole is needed, not that the Hawking-star claim is.
- **Physics value is trivial.** The result says an Eddington-limited hole has at least the Eddington mass for its own luminosity, never loses mass, and is lighter than its host star. This is the definition of the Eddington limit plus monotone mass. Bellinger et al. 2023 and Caplan et al. 2024 already cap Hawking-star accretion at the lesser of Bondi-convective and Eddington luminosity, and follow the hole growing until it eats the star into a sub-solar black hole. That is a stronger, quantitative version of this inequality chain. Caveat: a 2026 preprint (arXiv 2606.02726) argues the Eddington limit does not actually cap Ṁ in that spherical setup, which weakens the `eddington` axiom the result rests on.
- **Search:** "Hawking stars black hole Eddington limited accretion stellar core final black hole mass Bellinger Caplan 2023".
- **Verdict:** not worth keeping.

Sources:
- [Bellinger et al. 2023, arXiv 2312.06782](https://web3.arxiv.org/pdf/2312.06782)
- [Caplan, Bellinger, Santarelli, arXiv 2312.07647](https://arxiv.org/abs/2312.07647v1)
- [Santarelli, Caplan, Bellinger 2024, arXiv 2406.17052](https://arxiv.org/html/2406.17052v2)
- [Accretion of Primordial Black Holes in Stellar Interiors, arXiv 2606.02726](https://arxiv.org/pdf/2606.02726)
