# A black hole in an ordinary-looking star's core is gaining mass

- Hypothesis: #46 Some stars have black holes in their cores ([file](../../hypotheses/046-some-stars-have-black-holes-in-their-cores.md), [Lean](../../formal/H046.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [046-a-black-hole-in-an-ordinary-looking-star-s-core-is-gaining-m-try1.lean](046-a-black-hole-in-an-ordinary-looking-star-s-core-is-gaining-m-try1.lean)

## Result
There is a star and a black hole such that, at some time during the star's stellar phase:
1. the hole's horizon lies inside the star's core,
2. the star's radius and luminosity both lie within the observational scatter of a main-sequence star of the same mass, and
3. the hole's mass is strictly increasing at that moment (its time derivative is positive).

So the hole is actively eating the star while the star's surface gives no sign of it.

## How it follows from the hypothesis
1. The hypothesis gives a star `s`, a primordial hole `b`, a capture time `tc` with `onset ≤ tc ≤ birth`, and a time `t` in the stellar phase. At `t` the star looks ordinary and `0 < Lacc b t`.
2. Capture at birth says the hole is in the core at every time in `[tc, stop]`. Since `tc ≤ birth ≤ t ≤ stop`, the hole is in the core at `t`.
3. The hole is primordial, so `formed b ≤ tEarly`. Chaining `tEarly < onset < birth ≤ t` gives `formed b < t`. The growth law then gives `HasDerivAt (m b) ((1 - eff) * acc) t`, so `deriv (m b) t = (1 - eff) * acc`.
4. `Lacc = eff * acc * c²` is positive and `acc ≥ 0`. If `acc` were 0, `Lacc` would be 0, so `acc > 0`.
5. Since `eff < 1`, the factor `1 - eff` is positive, so `(1 - eff) * acc > 0`.

## Why the hypothesis is needed
In the toy world `demoW 0`, the hole sits in the star's core for the whole stellar phase, and the star satisfies every modelling assumption and looks ordinary. But the accretion strength is zero, so the hole's mass is the constant function `1 + 0 * t`, whose derivative is 0 everywhere. No star in that world hosts a growing hole, so `Result` fails. The positive accretion power assumed by the hypothesis, together with capture at birth and the primordial formation time, is what makes the growth law apply and the growth rate strictly positive.

```lean
/-- Some star, at a time in its stellar phase when it looks like an ordinary main sequence
star, hosts in its core a black hole whose mass is strictly increasing. -/
def Result (w : World) : Prop :=
  ∃ (s : Fin w.D.nS) (b : Fin w.D.nH) (t : ℝ),
    t ∈ Set.Icc (w.D.birth s) (w.D.stop s) ∧ w.D.InCore s b t ∧
      w.D.OrdinaryLooking s t ∧ 0 < deriv (w.D.m b) t
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** Numbered items 1–3 in the English match `Result` exactly: the hole is `InCore`, the star is `OrdinaryLooking`, and `0 < deriv (m b) t`. The closing line "So the hole is actively eating the star while the star's surface gives no sign of it" says more than `Result` does. `acc` is just "rest mass falling onto a hole". Nothing in `World` or `Result` says that mass comes from the star. "Gives no sign" also overstates `OrdinaryLooking`, which only means radius and luminosity fall within a tolerance that the toy sets at 50%. The English adds a physical reading the formal claim doesn't support, so I answer NO.
- **FROM_WILD.** `Result` comes from unpacking the hypothesis and then applying the modelling assumptions:
  - `OrdinaryLooking` is copied straight from the hypothesis.
  - Being in the core at `t` follows from `CapturedAtBirth`, because the capture interval covers `t`.
  - `0 < Lacc` gives `acc > 0`, since `Lacc = eff·acc·c²`.
  - The `growth` and `eff_lt` axioms then give `(1−eff)·acc > 0`.

  The wild parts of the hypothesis do no physical work. Primordial origin is used only to get `formed b < t`, which any hole formed before `t` would satisfy. Capture at birth is used only to show the hole is in the core at `t`, which any in-core hole would satisfy. The only step that matters is "accretion power > 0 ⇒ mass grows", and that is a modelling axiom applied in a trivial way. The `demoW 0` counterexample shows only that zero accretion gives zero growth, which says nothing about Hawking stars. The proof amounts to restating the hypothesis through the growth law.
- **NOVELTY.** A black hole in a star's core growing by accretion while the star still looks like a main-sequence star is the basic setup of Hawking (1971) and of Bellinger et al. 2023. Those papers say Hawking stars can live out their whole main sequence while the hole grows slowly by accretion. My search was "Hawking stars primordial black hole core accretion growth main sequence Bellinger Caplan 2023". Sources:
  - [Bellinger et al., arXiv:2312.06782](https://arxiv.org/html/2312.06782v1)
  - [Caplan et al., arXiv:2312.07647](https://arxiv.org/html/2312.07647v1)
  - [Red stragglers / sub-Chandrasekhar black holes, arXiv:2406.17052](https://arxiv.org/html/2406.17052v2)
  - [Ap&SS paper, s10509-024-04270-1](https://link.springer.com/article/10.1007/s10509-024-04270-1)
- **Verdict:** not worth keeping.
