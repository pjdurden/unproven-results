# An ordinary-looking Hawking star shines more brightly than its nuclear and thermal power allow

- Hypothesis: #46 Some stars have black holes in their cores ([file](../../hypotheses/046-some-stars-have-black-holes-in-their-cores.md), [Lean](../../formal/H046.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [046-an-ordinary-looking-hawking-star-shines-more-brightly-than-i-try1.lean](046-an-ordinary-looking-hawking-star-shines-more-brightly-than-i-try1.lean)

## Result
In any World where the hypothesis holds, at least one star has the following property at some moment in its stellar phase:
1. Its radius and luminosity are within the observational scatter of the main sequence values for its mass.
2. Its surface luminosity is strictly greater than the sum of its nuclear power and the power released from its thermal and gravitational reservoir.

So the star looks normal, yet its energy budget does not balance. Its fuel and its thermal-plus-gravitational energy together decrease more slowly than its luminosity requires. Nothing in the World axioms rules this out.

## How it follows from the hypothesis
1. The hypothesis gives a star `s`, a primordial hole `b`, and a time `t` in the stellar phase of `s`. At `t` the star looks ordinary and `0 < Lacc b t`.
2. Capture at birth gives a time `tc ≤ birth s` such that the hole is in the core for all times in `[tc, stop s]`. Since `birth s ≤ t ≤ stop s`, the hole is in the core at `t`.
3. Every hole has nonnegative accretion power, because `eff ≥ 0`, `acc ≥ 0` and `c² ≥ 0`. So every term of the indicator sum in the energy balance is nonnegative.
4. Because `b` is in the core at `t`, its term in that sum equals `Lacc b t`. Using step 3, the whole sum is at least `Lacc b t`.
5. The energy-balance axiom says `L = Lnuc + Lgrav + sum`. With steps 4 and 1 this gives `L ≥ Lnuc + Lgrav + Lacc b t > Lnuc + Lgrav`.

## Why the hypothesis is needed
In the World `demoW 0` the accretion strength is zero. There, `L = 1`, `Lnuc = 1` and `Lgrav = 0` throughout the stellar phase, so the inequality `Lnuc + Lgrav < L` never holds and Result fails. All the World axioms hold in that model. So the luminosity excess does not follow from the physics alone: it needs a hole that is in the core and accreting while the star looks ordinary.

```lean
/-- Some star, at some time in its life, looks like a main sequence star of its mass but
radiates strictly more than its nuclear and thermal-gravitational power together. -/
def Result (w : World) : Prop :=
  ∃ (s : Fin w.D.nS) (t : ℝ), t ∈ Set.Icc (w.D.birth s) (w.D.stop s) ∧
    w.D.OrdinaryLooking s t ∧ w.D.Lnuc s t + w.D.Lgrav s t < w.D.L s t
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH (NO):** The English says more than Result does, in three places.
  - "Its energy budget does not balance" is wrong. The `energy` axiom says the budget balances once you count accretion. Result only says L is more than Lnuc + Lgrav.
  - "Fuel and therm decrease more slowly than its luminosity requires" goes too far. The derivative axioms only hold on the open interval (birth, stop). Result allows t to be exactly birth or stop, where no derivative is given.
  - The title says the star shines more brightly "than its nuclear and thermal power allow". That suggests a paradox, but the axioms explicitly allow accretion power.
- **FROM_WILD (NO):** Result is a one-line consequence of the `energy` axiom plus `Lacc b t > 0` and `InCore` at t.
  - The `Primordial` condition is never used. The wild part of the claim, a primordial hole captured at birth, does no work.
  - `CapturedAtBirth` is used only to get `InCore` at time t.
  - All Result says is "a positive extra term in a sum of non-negative terms makes the sum bigger than the other terms." It holds just as well for any accreting hole that is in the core, whatever its origin or capture history.
  - The `demoW 0` counterexample only shows that you need some accretion. It does not show that the speculative part of the hypothesis matters.
  - Result restates the energy-accounting assumption written into the model. It is not a physical prediction.
- **NOVELTY (KNOWN):** The source papers already treat accretion luminosity as an extra term in the star's energy budget, on top of nuclear power. That is the starting idea of Hawking-star models. Bellinger et al. 2023 and Caplan et al. go further and say what happens when the hole's luminosity becomes large: the star expands and fusion is quenched. I ran one search: "Hawking stars primordial black hole core accretion luminosity main sequence Bellinger Caplan 2023".
  - [arXiv 2312.07647](https://arxiv.org/abs/2312.07647) ([html](https://arxiv.org/html/2312.07647v1), [ar5iv](https://ar5iv.labs.arxiv.org/html/2312.07647), [Springer](https://link.springer.com/article/10.1007/s10509-024-04270-1))
  - [arXiv 2312.06782](https://arxiv.org/html/2312.06782v1) (solar black hole: the Sun dims as accretion quenches fusion)
  - [arXiv 2406.17052](https://pdf.arxiv.org/pdf/2406.17052)
  - [arXiv 2606.02700](https://arxiv.org/pdf/2606.02700) (above about 1 L☉ of hole luminosity, the star expands and fusion quenches)
- **Verdict:** Not worth keeping.
