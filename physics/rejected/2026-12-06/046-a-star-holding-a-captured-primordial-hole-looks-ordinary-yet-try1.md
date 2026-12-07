# A star holding a captured primordial hole looks ordinary yet radiates more than its nuclear and thermal power

- Hypothesis: #46 Some stars have black holes in their cores ([file](../../hypotheses/046-some-stars-have-black-holes-in-their-cores.md), [Lean](../../formal/H046.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [046-a-star-holding-a-captured-primordial-hole-looks-ordinary-yet-try1.lean](046-a-star-holding-a-captured-primordial-hole-looks-ordinary-yet-try1.lean)

## Result
In any World where the hypothesis holds, some star at some moment in its stellar phase has these properties:
- its radius and luminosity agree with the main sequence relations for its mass, within the observational tolerance;
- its surface luminosity is strictly greater than the sum of its nuclear power and the power released from its thermal and gravitational reservoir.

So the star has a luminosity excess that its normal energy sources cannot account for, even though its surface observables look ordinary. This is a test that could separate such stars from normal ones: compare the measured luminosity with the nuclear output (inferred from neutrinos or asteroseismology) plus the Kelvin-Helmholtz term.

## How it follows from the hypothesis
1. The hypothesis supplies a star `s`, a hole `b` and a capture time `tc` with `onset ≤ tc ≤ birth`. The hole stays in the core of `s` for every time in `[tc, stop]`. It also supplies a time `t` in `[birth, stop]` at which `s` looks ordinary and `0 < Lacc b t`.
2. Because `tc ≤ birth ≤ t ≤ stop`, the hole is in the core at time `t`.
3. For every hole, the accretion power `eff · acc · c²` is nonnegative, because `eff ≥ 0`, `acc ≥ 0` and `c² ≥ 0`. So every term of the indicator sum in the energy balance is nonnegative.
4. The hole `b` is in the core at `t`, so its term in that sum equals `Lacc b t`. A nonnegative finite sum is at least any one of its terms, so the sum is at least `Lacc b t`, which is greater than 0.
5. The energy balance says `L = Lnuc + Lgrav + (that sum)`. Therefore `Lnuc + Lgrav < L` at the same time `t` when the star looks ordinary.

## Why the hypothesis is needed
In the toy world `demoW 0`, no hole accretes. Every star's luminosity is exactly `Lnuc + Lgrav = 1 + 0`, so no star ever has a luminosity excess and Result fails. All the physical modelling assumptions in `World` (energy balance, the Eddington limit, mass bounds and so on) are compatible with stars that have no excess. The strict excess appears only because the hypothesis puts an accreting hole inside the core of a star at a moment when that star looks ordinary.

```lean
/-- Some star, at some moment of its stellar phase, has main sequence surface observables
while radiating strictly more than its nuclear plus thermal/gravitational power. -/
def Result (w : World) : Prop :=
  ∃ (s : Fin w.D.nS) (t : ℝ), t ∈ Set.Icc (w.D.birth s) (w.D.stop s) ∧
    w.D.OrdinaryLooking s t ∧ w.D.Lnuc s t + w.D.Lgrav s t < w.D.L s t
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The "## Result" section of the English says what `Result` says: some star, at some time in [birth, stop], is OrdinaryLooking and has Lnuc + Lgrav < L. One small overreach: the headline says the star "holds a captured primordial hole", but `Result` doesn't mention any hole. The suggested test using neutrinos or asteroseismology is commentary, not a claim. I'm accepting this as a match, narrowly.
- **FROM_WILD.** The proof uses none of the wild content. It uses only "some hole is in the core and accreting at a moment when the star looks ordinary". It never uses the hole being primordial, captured at birth, or out of the core at onset. Also, the modelling assumption `energy` defines L as Lnuc + Lgrav + Σ(accretion terms from holes in the core). So any positive accretion term gives L > Lnuc + Lgrav immediately. That is the definition unpacked, not a consequence of the Hawking-star idea. The excess comes from the bookkeeping axiom, which "counts" any accreting in-core hole as luminosity. Primordial origin and capture at birth are decorative. A weaker, non-wild hypothesis gives the same result: any hole of any origin that later wanders into a core and accretes. The `notAlways` check only shows that some worlds have no accretion. It doesn't show that the wild part matters.
- **NOVELTY.** It's well known that a Hawking star has extra luminosity from accretion beyond fusion. That is how the concept is defined: the star is "partially powered by accretion". Bellinger et al. 2023 modelled these stars in MESA. Caplan, Bellinger & Santarelli (arXiv:2312.07647) discuss how they evolve and whether they can be told apart from normal stars, including with helioseismology. Santarelli et al. (2024) report that they can stay on the main sequence for a long time. The result adds nothing new.
- **Verdict:** Not worth keeping. It's a definitional tautology and the wild hypothesis is decorative.

Search: "Hawking stars primordial black hole accretion luminosity main sequence Bellinger Caplan 2023"

Sources:
- [Caplan, Bellinger & Santarelli, arXiv:2312.07647](https://arxiv.org/abs/2312.07647v2)
- [ar5iv version of 2312.07647](https://ar5iv.labs.arxiv.org/html/2312.07647)
- [Santarelli et al., arXiv:2406.17052](https://arxiv.org/html/2406.17052v2)
- [Hawking star (Wikipedia)](https://Www.Wikipedia.org/wiki/Hawking_star)
