# A star that looks ordinary radiates more than its nuclear and thermal sources supply, and the surplus has an Eddington bound

- Hypothesis: #46 Some stars have black holes in their cores ([file](../../hypotheses/046-some-stars-have-black-holes-in-their-cores.md), [Lean](../../formal/H046.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [046-a-star-that-looks-ordinary-radiates-more-than-its-nuclear-an-try3.lean](046-a-star-that-looks-ordinary-radiates-more-than-its-nuclear-an-try3.lean)

## Result
Some star, at some moment while it is a star, has three properties at once:

1. Its radius and luminosity are within the observational scatter of a main sequence star of the same mass.
2. Its luminosity is strictly larger than its nuclear power plus the power released from its thermal and gravitational reservoir.
3. The opacity κ times this unexplained surplus is at most n_H · 4πGcM, where M is the star's mass and n_H is the number of black holes in the population. So the surplus is never more than n_H Eddington luminosities of a body as massive as the whole star.

The standard energy budget of stellar structure (luminosity = nuclear + thermal and gravitational) therefore fails for a star whose surface observables look normal. The star's own mass limits how large that failure can be.

## How it follows from the hypothesis
1. The hypothesis gives a star s, a hole b and a time t with birth ≤ t ≤ stop. At t the star looks ordinary and 0 < Lacc(b, t). Capture at birth gives a time tc ≤ birth such that b is in the core at every time from tc to stop. Since tc ≤ birth ≤ t, the hole is in the core at t.
2. Every accretion power eff·acc·c² is nonnegative, so every term of the indicator sum in the energy balance axiom is nonnegative. Hole b is in the core, so its term equals Lacc(b, t). The sum is therefore at least Lacc(b, t) > 0.
3. Energy balance says L = Lnuc + Lgrav + (that sum). So L − (Lnuc + Lgrav) ≥ Lacc(b, t) > 0.
4. Each term of the sum also has an upper bound. For a hole in the core, the Eddington axiom gives Lacc ≤ 4πGc·m/κ, and the axiom m < M turns this into ≤ 4πGc·M/κ. A hole outside the core contributes 0. Zero is also ≤ 4πGc·M/κ, because G, c, M and κ are positive. Adding the n_H terms bounds the sum by n_H · 4πGcM/κ.
5. Multiplying by κ > 0 gives κ·(L − Lnuc − Lgrav) ≤ n_H · 4πGcM.

## Why the hypothesis is needed
The toy world `demoW 0` satisfies every World axiom, but no hole accretes in it. Its star has L = 1, Lnuc = 1 and Lgrav = 0, so the surplus is exactly 0 and the Result fails. The modelling axioms on their own therefore allow a star whose luminosity is fully covered by nuclear and thermal power. A positive surplus in an ordinary-looking star appears only when a hole captured at birth is still accreting inside the core during the stellar phase, and that is what the hypothesis supplies.

```lean
/-- Luminosity not supplied by nuclear burning or by the thermal and gravitational reservoir. -/
def unexplained (D : StellarData) (s : Fin D.nS) (t : ℝ) : ℝ :=
  D.L s t - (D.Lnuc s t + D.Lgrav s t)

def Result (w : World) : Prop :=
  ∃ (s : Fin w.D.nS) (t : ℝ), t ∈ Set.Icc (w.D.birth s) (w.D.stop s) ∧
    w.D.OrdinaryLooking s t ∧ 0 < unexplained w.D s t ∧
    w.D.kappa * unexplained w.D s t ≤
      (w.D.nH : ℝ) * (4 * Real.pi * w.D.G * w.D.c * w.D.M s t)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** Points 1–3 of the English say what Result says: some star at some time t in [birth, stop] looks ordinary, has a positive surplus L − (Lnuc + Lgrav), and κ·surplus ≤ n_H·4πGcM. The closing line, "the standard energy budget therefore fails", is a reading of that bound, not an extra claim. The phrase "n_H Eddington luminosities of a body as massive as the whole star" is also fine.
- **From the wild part.** This is the fatal problem. The `energy` axiom defines the surplus as exactly the sum of in-core accretion powers, L − Lnuc − Lgrav = Σ Lacc. So "surplus > 0" just restates the hypothesis clause `0 < Lacc b t` once b is in the core. The upper bound comes only from the modelling axioms `eddington`, `m_lt` and the positivity axioms, with no input from the hypothesis.
- **What the hypothesis actually contributes.** `Primordial b` is never used. `CapturedAtBirth` is used only to place b in the core at time t. The wild content is primordial origin, capture at birth, and a long-lived ordinary-looking star being eaten. None of it affects the conclusion. Drop it and the result still follows from the much weaker assumption "some hole in some core accretes at t while the star looks ordinary".
- **`notAlways` proves little.** It only shows that the axioms allow zero accretion, which is unsurprising since accretion enters the energy balance as its own term.
- **Net.** The Result is the energy-balance axiom plus the Eddington axiom applied to a hypothesis that is already partly instantiated. It is a tautology dressed up as a theorem.
- **Novelty.** That a Hawking star has extra accretion luminosity on top of nuclear and gravitational power is the defining idea of the Hawking-star papers. My search turned up the papers but no explicit mention of the Eddington limit. Capping that luminosity at Eddington is standard accretion physics, and I believe Bellinger et al. 2023 use Eddington-capped accretion, but I did not confirm this. The search was "Hawking stars primordial black hole stellar core accretion luminosity Eddington Bellinger Caplan", and the results confirm the core concept:
  - [arXiv:2312.07647 (Caplan, Bellinger & Santarelli, "Is there a black hole in the center of the Sun?")](https://arxiv.org/abs/2312.07647) and its [HTML version](https://arxiv.org/html/2312.07647v1): stars partly powered by accretion onto a central black hole, with a constant-efficiency scheme and a photon-trapping scheme.
  - [Ap&SS paper, Springer](https://link.springer.com/article/10.1007/s10509-024-04270-1): the journal version of the paper above.
  - [arXiv:2406.17052 (Santarelli, Caplan & Bellinger 2024)](https://arxiv.org/html/2406.17052v2): Hawking stars as a route to sub-Chandrasekhar-mass black holes and red stragglers.
- **Verdict.** Not worth keeping.
