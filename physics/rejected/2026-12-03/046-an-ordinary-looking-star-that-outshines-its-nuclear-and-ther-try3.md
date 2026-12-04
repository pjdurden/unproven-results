# An ordinary-looking star that outshines its nuclear and thermal sources, with the excess capped by its core radius independently of G

- Hypothesis: #46 Some stars have black holes in their cores ([file](../../hypotheses/046-some-stars-have-black-holes-in-their-cores.md), [Lean](../../formal/H046.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [046-an-ordinary-looking-star-that-outshines-its-nuclear-and-ther-try3.lean](046-an-ordinary-looking-star-that-outshines-its-nuclear-and-ther-try3.lean)

## Result
Some star, at some moment of its life, has these three properties together:

1. **It looks ordinary.** Its radius and luminosity lie within the observational tolerance of the main sequence values for its mass.
2. **It has a luminosity excess.** Its surface luminosity is strictly larger than its nuclear power plus its thermal and gravitational power. Call the difference the excess, `excess = L − Lnuc − Lgrav`. A neutrino or helioseismic measurement of the nuclear output would come up short of the light the star emits.
3. **The excess has a ceiling that does not involve G.** With `κ` the opacity and `nH` the number of holes in the population:
   - `κ · excess < 2π c³ nH r_core`
   - and, in terms of quantities you can observe, `κ · excess < 2π c³ nH (1 + tol) R_ms(M)`.

   Neither bound contains Newton's constant.

## How it follows from the hypothesis
1. The hypothesis gives a star `s`, a hole `b` and a time `t` in the star's life. At `t` the star looks ordinary and `L_acc(b,t) > 0`. Capture at birth puts the hole in the core from some `tc ≤ birth` until the star stops. Since `tc ≤ birth ≤ t`, the hole is in the core at `t`.
2. Accretion power `eff · acc · c²` is never negative. So every term of the indicator sum in the energy balance is nonnegative.
3. The energy balance says the excess equals the sum of accretion power over the holes in the core. That sum is at least the term for `b`, which is `L_acc(b,t) > 0`. So the excess is positive.
4. Cap for one hole. Take any hole in the core. Its distance from the centre is nonnegative, so its horizon satisfies `2Gm/c² < r_core`, that is `2Gm < r_core c²`. The Eddington limit gives `κ L_acc ≤ 4πGcm = 2πc(2Gm)`. Chaining the two gives `κ L_acc < 2π c³ r_core`. G cancels.
5. Sum over all holes:
   - A hole in the core contributes less than `B = 2π c³ r_core` (step 4).
   - A hole outside the core contributes 0, which is less than `B` because `r_core > 0`.
   - Hole `b` contributes strictly less than `B`.

   Using `Finset.sum_lt_sum`, this gives `κ · excess < nH · B`.
6. Ordinary looking gives `R ≤ (1 + tol) R_ms(M)`, and `r_core < R`. Also `nH ≥ 1`, because `b` exists. Multiplying by `2π c³ nH > 0` gives the observable bound.

## Why the hypothesis is needed
- **What the hypothesis supplies.** On its own, the World axioms only give the ceiling. The strict lower bound needs the hypothesis: an ordinary-looking star with a hole in its core that is accreting at that moment.
- **Counterexample.** In `demoW 0`, every star's luminosity equals `Lnuc + Lgrav` exactly. The excess is zero there, so Result fails (`needs`).
- **What the proof does not use.** It does not use that the hole is primordial, that it was outside the core at onset, or that `L_acc < L`. It uses capture only to put the hole in the core at time `t`.

```lean
/-- Power radiated beyond the nuclear and the thermal/gravitational sources. -/
def excess (w : World) (s : Fin w.D.nS) (t : ℝ) : ℝ :=
  w.D.L s t - w.D.Lnuc s t - w.D.Lgrav s t

/-- Some star, at a moment when it looks like an ordinary main sequence star, radiates strictly
more than its nuclear plus thermal power, and this excess is capped, independently of `G`, by
`2π c³ nH / κ` times its core radius, hence by the same factor times `(1 + tol) R_ms(M)`. -/
def Result (w : World) : Prop :=
  ∃ (s : Fin w.D.nS) (t : ℝ), t ∈ Set.Icc (w.D.birth s) (w.D.stop s) ∧
    w.D.OrdinaryLooking s t ∧ 0 < excess w s t ∧
    w.D.kappa * excess w s t <
      2 * Real.pi * w.D.c ^ 3 * (w.D.nH : ℝ) * w.D.coreR s t ∧
    w.D.kappa * excess w s t <
      2 * Real.pi * w.D.c ^ 3 * (w.D.nH : ℝ) * ((1 + w.D.tol) * w.D.Rms (w.D.M s t))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English states what Result states: some star at some time in its life looks ordinary, has excess = L − Lnuc − Lgrav > 0, and has κ·excess below both 2πc³·nH·r_core and 2πc³·nH·(1+tol)·R_ms(M). The sentence "a neutrino or helioseismic measurement … would come up short" is commentary, not part of the formal claim. It also assumes Lnuc is what such measurements see, which the model never says. I'm not counting it as a claim, but it should be cut or marked as interpretation.
- **Positive excess is a restatement.** The hypothesis already says a hole in the core has L_acc > 0 and contributes part of the star's light. The `energy` axiom defines the excess as the sum of L_acc over holes in the core. So excess > 0 is the hypothesis's "partly powered by accretion" clause pushed through a definition. Nothing more is derived.
- **The ceiling comes only from the model's assumptions and holds in every World.** It chains the `eddington` axiom (κ·L_acc ≤ 4πGcm) with the `InCore` definition (2Gm/c² < r_core), which gives κ·L_acc < 2πc³·r_core. That is the textbook Eddington luminosity rewritten with the Schwarzschild radius: L_Edd = 4πGMc/κ = 2πc³R_s/κ. The G cancels by a one-line substitution; it says nothing about physics. Summing over holes and applying r_core < R ≤ (1+tol)·R_ms adds nothing new. The factor nH is also a weak, population-dependent cap, not a property of the star.
- **The wild part is unused.** The proof never uses that the hole is primordial, the capture at birth (other than to place the hole in the core at time t), the condition L_acc < L, or anything about abnormal evolution or collapse into a sub-solar black hole. Hawking-star physics plays no part beyond "a hole is in the core and accreting." The counterexample `demoW 0` only shows that a world with no accretion has no excess, which is trivial.
- **Novelty.** The Eddington limit L_Edd = 4πGMc/κ is standard, and writing it with R_s = 2GM/c² as 2πc³R_s/κ is a one-step substitution. I found no source that prints that exact form, but it is not new. Sources: [Lecture notes on accretion disk physics](https://arxiv.org/pdf/2201.07262), [Maximum Accretion Efficiency in GR](https://arxiv.org/pdf/astro-ph/9811402), [Radiation processes and models](https://arxiv.org/pdf/1804.03451), [Accretion Disks](https://arxiv.org/pdf/astro-ph/0003144). The hypothesis comes from Bellinger et al., [arXiv:2312.07647](https://arxiv.org/abs/2312.07647).
- **Verdict: don't keep it.**
