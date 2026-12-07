# A star that looks ordinary yet shines more than its nuclear and thermal power

- Hypothesis: #46 Some stars have black holes in their cores ([file](../../hypotheses/046-some-stars-have-black-holes-in-their-cores.md), [Lean](../../formal/H046.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [046-a-star-that-looks-ordinary-yet-shines-more-than-its-nuclear-try1.lean](046-a-star-that-looks-ordinary-yet-shines-more-than-its-nuclear-try1.lean)

## Result
In any World where the hypothesis holds, there is a star and a moment in its life where two things are true together:
- its surface radius and luminosity fall within the observational scatter of the main sequence for its mass;
- its luminosity is strictly greater than its nuclear power plus the power drawn from its thermal and gravitational reservoir.

The Result does not mention black holes. It is an energy-budget anomaly you could look for in stellar populations: a star that looks normal but radiates more than its nuclear burning and contraction can supply.

## How it follows from the hypothesis
1. The hypothesis gives a star `s`, a hole `b`, a capture time `tc` with `onset ≤ tc ≤ birth`, and a time `t` in `[birth, stop]`. At `t` the star looks ordinary and `0 < Lacc b t`.
2. Capture says the hole stays in the core from `tc` until `stop`. Since `tc ≤ birth ≤ t ≤ stop`, the hole is in the core at `t`.
3. Every hole has nonnegative accretion power, because `eff ≥ 0`, `acc ≥ 0` and `c² ≥ 0`. So each term of the indicator sum in the energy balance is nonnegative.
4. Because `b` is in the core at `t`, its term in the sum equals `Lacc b t`. A sum of nonnegative terms is at least any one of its terms, so the sum is at least `Lacc b t`, which is positive.
5. The energy balance says `L = Lnuc + Lgrav + (that sum)`. So `Lnuc + Lgrav < L` at `t`, and the star looks ordinary at that same moment.

## Why the hypothesis is needed
The modelling axioms allow worlds with no accretion power at all. In the toy world `demoW 0`, the accretion strength is zero. There the luminosity is exactly `1 + 0`, which equals nuclear plus thermal power (`1 + 0`) at every time. No star ever radiates more than its nuclear and thermal power, so the Result fails. The extra luminosity comes only from a captured hole that is actively accreting while the star still looks ordinary, which is the wild content of the hypothesis.

```lean
/-- Some star, at a time when it looks like an ordinary main sequence star, radiates more
than the combined power of nuclear burning and its thermal and gravitational reservoir. -/
def Result (w : World) : Prop :=
  ∃ (s : Fin w.D.nS) (t : ℝ), t ∈ Set.Icc (w.D.birth s) (w.D.stop s) ∧
    w.D.OrdinaryLooking s t ∧ w.D.Lnuc s t + w.D.Lgrav s t < w.D.L s t
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English describes Result accurately: some star, at some time in [birth, stop], is OrdinaryLooking and has Lnuc + Lgrav < L. The sentence "does not mention black holes" is true. The "How it follows" section matches the derivation.
- **FROM_WILD: NO, because Result is close to a restatement of the Hypothesis.** The Hypothesis already states that the star looks ordinary at t, that 0 < Lacc b t, and that Lacc b t < L s t. The `energy` axiom defines L as Lnuc + Lgrav + (sum of Lacc over holes in the core). So "L > Lnuc + Lgrav" is "some hole in the core has positive Lacc", rewritten through that axiom. No physics is derived here. It is bookkeeping in a model that puts accretion power into the luminosity by fiat.
- **The wild parts are decorative.** `Primordial b` is never used. `CapturedAtBirth` is used only to show that b is in the core at t. Any hole of any origin, sitting in the core and accreting at that single moment, gives the same Result. The parts of the claim that make it wild (primordial origin, capture at star birth, abnormal evolution, collapse into a sub-solar black hole) play no role.
- **The counterexample proves little.** `demoW 0` shows only that the axioms allow zero accretion. That rules out a tautology, not a trivial reduction.
- **Physics criticism.** Lgrav (the power drawn from the thermal and gravitational reservoir) is unconstrained in sign or size apart from `therm_deriv`. So "L exceeds nuclear plus thermal power" cannot be observed: Lnuc and Lgrav are not surface observables. The proposed population test is therefore not operational as stated.
- **Novelty.** A Hawking star is defined in the literature as a Sun-like star partly powered by accretion luminosity from a central black hole. The "excess luminosity beyond fusion while looking main-sequence" idea is the definition of the concept, not a new consequence. Sources: Bellinger et al. 2023; Caplan, Bellinger and Santarelli 2023/2024.
- **Search:** "Hawking stars central black hole accretion luminosity main sequence Bellinger Caplan 2023".
- **Verdict:** not worth keeping.

Sources:
- [arXiv:2312.07647 (abstract)](https://arxiv.org/abs/2312.07647v2)
- [arXiv:2312.07647 (HTML)](https://arxiv.org/html/2312.07647v1)
- [Springer, Ap&SS version](https://link.springer.com/article/10.1007/s10509-024-04270-1)
- [arXiv:2406.17052, Sub-Chandrasekhar BHs and red stragglers via Hawking stars](https://arxiv.org/html/2406.17052v2)
