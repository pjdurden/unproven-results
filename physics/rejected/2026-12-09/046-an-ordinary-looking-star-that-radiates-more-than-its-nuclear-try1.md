# An ordinary-looking star that radiates more than its nuclear and thermal sources supply

- Hypothesis: #46 Some stars have black holes in their cores ([file](../../hypotheses/046-some-stars-have-black-holes-in-their-cores.md), [Lean](../../formal/H046.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [046-an-ordinary-looking-star-that-radiates-more-than-its-nuclear-try1.lean](046-an-ordinary-looking-star-that-radiates-more-than-its-nuclear-try1.lean)

## Result
At least one star has a moment in its stellar phase when two things hold together. It looks like a normal main sequence star of its mass, with radius and luminosity inside the observational tolerance. And its surface luminosity is strictly greater than its nuclear power plus the power drawn from its thermal and gravitational reservoir:

L(s,t) > Lnuc(s,t) + Lgrav(s,t).

So by the two standard stellar energy budgets, this star shines more than it can account for. Fuel use (the rate dfuel/dt = -Lnuc) and contraction or cooling (dtherm/dt = -Lgrav) together fall short of what the star radiates. Measuring that shortfall in an otherwise normal-looking star is a direct observational signature.

## How it follows from the hypothesis
1. The hypothesis gives a star s and a hole b. The hole was captured at birth, so there is a capture time tc with onset ≤ tc ≤ birth, and the hole stays in the core for every time in [tc, stop]. It also gives a time t in [birth, stop] at which the star looks ordinary and 0 < Lacc(b,t).
2. Since tc ≤ birth ≤ t ≤ stop, t lies in [tc, stop], so b is in the core of s at time t.
3. Every accretion power is non-negative: Lacc = eff · acc · c², and each factor is at least 0. So every term of the indicator sum in the energy balance is at least 0.
4. Hole b is in the core at time t, so its own term in that sum equals Lacc(b,t) > 0. A sum of non-negative terms is at least any single term, so the total accretion contribution is strictly positive.
5. The energy balance says L = Lnuc + Lgrav + (accretion sum). With step 4 this gives L > Lnuc + Lgrav at a time when the star looks ordinary.

## Why the hypothesis is needed
In the world `demoW 0`, the hole does not accrete: acc = 0, so Lacc = 0. The single star then has L = 1 = Lnuc + Lgrav at every time, and no star ever radiates more than its nuclear and thermal power. The physical assumptions in `World` allow this, so the excess luminosity comes only from the claim that a captured hole is feeding the star.

```lean
/-- Some star, at some time in its life, looks like a main sequence star of its mass while
its luminosity exceeds the sum of its nuclear power and its thermal-gravitational power. -/
def Result (w : World) : Prop :=
  ∃ (s : Fin w.D.nS) (t : ℝ), t ∈ Set.Icc (w.D.birth s) (w.D.stop s) ∧
    w.D.OrdinaryLooking s t ∧ w.D.Lnuc s t + w.D.Lgrav s t < w.D.L s t
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The core English sentence says the same thing as `Result`: some star at some time in [birth, stop] has `OrdinaryLooking` true and L > Lnuc + Lgrav. Two lines in the write-up go further than the theorem. "Shines more than it can account for" sounds like a mystery, but in this model the gap is exactly the accretion term, so nothing is unexplained. "Measuring that shortfall … is a direct observational signature" is wrong: Lnuc and Lgrav are inside the model and can't be observed directly. Neither line is formalized. Treated as commentary, the claim matches.
- **From the wild part: no.** `Result` follows almost by definition from the `energy` axiom: L = Lnuc + Lgrav + Σ(in-core Lacc), with every term ≥ 0. Any in-core hole with Lacc > 0 gives the result.
  - `Primordial` is never used. A hole that formed late would give the same conclusion.
  - `CapturedAtBirth` is only used to show the hole is in the core at time t.
  - The `OrdinaryLooking` condition is copied unchanged from hypothesis to result.
  - So the "theorem" just rewrites "partly powered by accretion" as "luminosity is more than the non-accretion sources". It is a weakening of the hypothesis built into the modelling assumptions. The `demoW 0` counterexample only shows that accretion has to be non-zero, which is a definition, not physics.
  - Nothing about the speculative content (capture at star birth, the hole having a primordial origin, abnormal evolution, collapse to sub-solar black holes) affects the conclusion.
- **Novelty: known.** Bellinger et al. 2023 coined "Hawking stars" and model them with a black hole luminosity added to fusion. Caplan et al. 2024 report that fusion shuts off once the hole's luminosity passes about L☉. In the existing literature, extra luminosity from accretion is the starting assumption, not a new consequence. Search: "Hawking stars primordial black hole core accretion luminosity main sequence Bellinger Caplan 2023".
- **Verdict:** not worth keeping. It's a tautology about the energy budget, decorated with the hypothesis.

Sources:
- [Caplan, Bellinger & Santarelli, arXiv:2312.07647 (ar5iv)](https://ar5iv.labs.arxiv.org/html/2312.07647)
- [arXiv:2312.07647 PDF](https://arxiv.org/pdf/2312.07647)
- [Santarelli, Caplan & Bellinger, arXiv:2406.17052](https://arxiv.org/html/2406.17052v2)
- [Springer s10509-024-04270-1](https://link.springer.com/article/10.1007/s10509-024-04270-1)
