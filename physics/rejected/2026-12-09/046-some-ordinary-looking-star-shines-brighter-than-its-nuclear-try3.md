# Some ordinary-looking star shines brighter than its nuclear and thermal power, and the excess is capped by the Eddington luminosity of the holes in its core

- Hypothesis: #46 Some stars have black holes in their cores ([file](../../hypotheses/046-some-stars-have-black-holes-in-their-cores.md), [Lean](../../formal/H046.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [046-some-ordinary-looking-star-shines-brighter-than-its-nuclear-try3.lean](046-some-ordinary-looking-star-shines-brighter-than-its-nuclear-try3.lean)

## Result
In every World where the hypothesis holds, there is some star and some moment in its stellar phase with three properties:
1. The star looks ordinary: its radius and luminosity match the main sequence relations for its mass, within the observational scatter.
2. Its surface luminosity is strictly larger than its nuclear power plus the power released from its thermal and gravitational reservoir. So the nuclear and thermal sources together leave part of the light unexplained.
3. This unexplained excess, `L − Lnuc − Lgrav`, is at most `4πGc·M_core/κ`. Here `M_core` is the total mass of all black holes whose horizons lie in the core at that moment. That bound is the Eddington luminosity of the core holes taken together.

For observers: surface data alone cannot tell this star apart from a normal main sequence star. A direct measure of its nuclear power, such as its neutrino output, would still come out too low for its luminosity. The size of the shortfall also gives a lower bound on the black hole mass in the core: `M_core ≥ κ·(L − Lnuc − Lgrav)/(4πGc) > 0`.

## How it follows from the hypothesis
1. The hypothesis gives a star `s`, a hole `b` captured at the star's birth, and a time `t` in the stellar phase. At `t` the star looks ordinary and `0 < Lacc b t`.
2. Capture at birth means the hole is in the core for every time from some `tc ≤ birth` to `stop`. Since `birth ≤ t ≤ stop`, the hole is in the core at `t`.
3. The energy balance axiom turns `L − Lnuc − Lgrav` into a sum over all holes. Each hole adds its accretion power if it is in the core at `t`, and zero otherwise (`excess_eq`).
4. Every accretion power is nonnegative, because the efficiency, the accretion rate and `c²` are all nonnegative (`Lacc_nonneg`). So every term in the sum is nonnegative. The term for hole `b` equals `Lacc b t > 0`, so the whole sum is positive (`excess_pos`).
5. Each term with a hole in the core is at most `(4πGc/κ)·m`, by the Eddington axiom. Each term with a hole outside the core is `0`, which equals `(4πGc/κ)·0`. Summing the terms and factoring out the constant gives the cap `4πGc·M_core/κ` (`excess_le`).
6. Combining steps 1 to 5, with the ordinary look taken from step 1, gives `Result`.

## Why the hypothesis is needed
In the World axioms, energy balance lets a star's luminosity equal its nuclear plus thermal power exactly. Nothing in the axioms forces any star to have a light excess. A star with no hole in its core, or with only holes that are not accreting, has `L = Lnuc + Lgrav`.

The toy world `demoW 0` shows this. There `L = 1`, `Lnuc = 1` and `Lgrav = 0` at all times, so the excess is zero and `Result` fails (`needs`).

The hypothesis supplies the missing pieces:
- a hole held in the core across the whole stellar phase, which comes from capture at birth;
- accretion onto that hole at a moment when the star still looks ordinary.

The proof of `main` does not use the part of the hypothesis saying the hole is primordial.

```lean
/-- Total mass of the holes whose horizons lie in the core of star `s` at time `t`. -/
def coreHoleMass (D : StellarData) (s : Fin D.nS) (t : ℝ) : ℝ :=
  ∑ b, Set.indicator {b | D.InCore s b t} (fun b => D.m b t) b

/-- Some star, at some moment of its stellar phase, looks like an ordinary main sequence star,
yet its luminosity strictly exceeds its nuclear plus thermal power, and the excess is at most
the Eddington luminosity of the total hole mass in its core. -/
def Result (w : World) : Prop :=
  ∃ (s : Fin w.D.nS) (t : ℝ), t ∈ Set.Icc (w.D.birth s) (w.D.stop s) ∧
    w.D.OrdinaryLooking s t ∧
    0 < w.D.L s t - w.D.Lnuc s t - w.D.Lgrav s t ∧
    w.D.L s t - w.D.Lnuc s t - w.D.Lgrav s t ≤
      4 * Real.pi * w.D.G * w.D.c * coreHoleMass w.D s t / w.D.kappa
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**MATCH.** The headline and points 1–3 do match `Result`. That covers the existence of a star and a time in its stellar phase, `OrdinaryLooking`, an excess above zero, and a cap on the excess of `4πGc·coreHoleMass/κ`. The lower bound on `M_core` also follows from the cap by algebra, given `G, c, κ > 0`. The "For observers" paragraph claims more than `Result` says, though:
- "Surface data alone cannot tell this star apart from a normal main sequence star" is too strong. `OrdinaryLooking` only puts R and L within a relative tolerance `tol < 1` of the `Rms`/`Lms` relations, and the toy model allows up to 50%. Nothing about effective temperature, spectra, oscillation modes or other surface data is modelled.
- "A direct measure of its nuclear power, such as its neutrino output, would still come out too low" adds a link between `Lnuc` and neutrino flux that isn't in the formalism.

So the English is more than `Result`, and the answer is NO.

**FROM_WILD.** Most of the result comes from the modelling axioms; the hypothesis only supplies trivial pieces.
- The `energy` axiom defines `L − Lnuc − Lgrav` as the sum of `Lacc` over the holes in the core. The upper bound is then just the `eddington` axiom summed over those holes. It needs nothing from the hypothesis and holds in every World.
- The hypothesis supplies only two things: `OrdinaryLooking s t`, which is copied straight through, and one in-core hole with `Lacc b t > 0`, which makes the sum positive.
- The proof itself says the primordial part is never used. Capture at birth is used only to get "in core at t", which a plain `InCore s b t` would give just as well.
- So the wild content (primordial origin, capture during collapse, abnormal evolution, collapse into a sub-solar black hole) does no work. What's left is "a positive term in a sum of non-negative terms makes the sum positive, and the axiom bounds each term." That is a restatement of the axioms plus one instance.

**NOVELTY.** That a "Hawking star" gets part of its luminosity from accretion onto a central black hole, capped by the Eddington luminosity of the hole mass, is the starting point of the literature, not a new result:
- Hawking (1971) proposed that a primordial black hole could supply part of the Sun's luminosity.
- Bellinger et al. (2023) modelled Sun-like stars with central black holes and an accretion luminosity term.
- Caplan, Bellinger and Santarelli (arXiv:2312.07647) conclude that the Sun probably has no central black hole.
- Caplan et al. (2024) extend this to sub-Chandrasekhar black holes and red stragglers.

My search didn't find a source that names the Eddington cap explicitly. It is still the standard limit on accretion luminosity, so the cap isn't new either.

Verdict: not worth keeping.

Search: "Hawking stars primordial black hole stellar core accretion luminosity Eddington limit Bellinger Caplan 2023".

Sources:
- [arXiv:2312.07647 (Caplan, Bellinger, Santarelli)](https://arxiv.org/abs/2312.07647)
- [ar5iv HTML of 2312.07647](https://ar5iv.labs.arxiv.org/html/2312.07647)
- [arXiv:2406.17052 (Hawking stars in ultra-faint dwarfs)](https://arxiv.org/html/2406.17052v2)
- [Springer Ap&SS PDF, 10.1007/s10509-024-04270-1](https://link.springer.com/content/pdf/10.1007/s10509-024-04270-1.pdf)
