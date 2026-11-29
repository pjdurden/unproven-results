# An ordinary-looking star whose nuclear and thermal power fall short of its luminosity while a pre-stellar black hole in its core is gaining mass

- Hypothesis: #46 Some stars have black holes in their cores ([file](../../hypotheses/046-some-stars-have-black-holes-in-their-cores.md), [Lean](../../formal/H046.lean))
- Date: 2026-11-29
- Status: REJECTED
- Lean: [046-an-ordinary-looking-star-whose-nuclear-and-thermal-power-fal-try3.lean](046-an-ordinary-looking-star-whose-nuclear-and-thermal-power-fal-try3.lean)

## Result
In any world where the hypothesis holds, there is a star s and a moment t in its stellar phase where all of the following are true:
1. The star's radius and luminosity match the main sequence relations for its mass, within the observational tolerance.
2. Its nuclear power plus the power drawn from its thermal and gravitational reservoir is strictly less than its surface luminosity: Lnuc + Lgrav < L. An observer who infers the star's internal power from its surface would overestimate the nuclear burning rate, for example the neutrino output.
3. A black hole sits inside the star's core at that moment. The hole formed before the collapse of any star's cloud began, and its mass is strictly increasing at t, with a positive rate of change dm/dt > 0.

## How it follows from the hypothesis
1. The hypothesis gives a star s and a hole b with b primordial and captured at birth. It also gives a time t in [birth, stop] where s looks ordinary and 0 < L_acc(b, t) < L(s, t).
2. Capture gives a time tc ≤ birth such that b is in the core of s at every time in [tc, stop]. Since t lies in [birth, stop], b is in the core at t.
3. Every accretion power is nonnegative, because the efficiency, the accretion rate and c² are all nonnegative. So every term of the indicator sum in the energy balance is nonnegative. Since b is in the core, its term equals L_acc(b, t). `Finset.single_le_sum` then gives L_acc(b, t) ≤ Σ.
4. Energy balance says L = Lnuc + Lgrav + Σ. Combined with L_acc(b, t) > 0, this gives Lnuc + Lgrav < L.
5. Primordial means formed(b) ≤ tEarly, and `early` says tEarly < onset(s') for every star s'. So b is older than the onset of every star.
6. L_acc = eff·acc·c² > 0 and acc ≥ 0 together force acc > 0, because acc = 0 would make L_acc vanish. With eff < 1, the growth rate (1 − eff)·acc is strictly positive.
7. formed(b) ≤ tEarly < onset(s) < birth(s) ≤ t, so the growth law applies at t. It gives HasDerivAt (m b) ((1 − eff)·acc) t with a positive rate.

## Why the hypothesis is needed
The modelling axioms allow a star with no accretion power at all. In that case energy balance gives exactly L = Lnuc + Lgrav, and the star has no luminosity deficit. The toy world `demoW 0` is such a case: one star of luminosity 1 = Lnuc, Lgrav = 0, and a hole with zero accretion rate. There, Lnuc + Lgrav < L would read 1 + 0 < 1 + 0, which is false, so `Result` fails. The strict shortfall and the strictly growing hole both come from the wild content: a hole in the core is actually accreting and supplies a positive share of the light of a star that still looks normal.

```lean
/-- Some star, at some moment of its life, looks like an ordinary main sequence star while
its nuclear plus thermal power is strictly below its luminosity, and a black hole older
than every star sits in its core and is gaining mass at a positive rate at that moment. -/
def Result (w : World) : Prop :=
  ∃ (s : Fin w.D.nS) (t : ℝ), t ∈ Set.Icc (w.D.birth s) (w.D.stop s) ∧
    w.D.OrdinaryLooking s t ∧
    w.D.Lnuc s t + w.D.Lgrav s t < w.D.L s t ∧
    ∃ b : Fin w.D.nH, w.D.InCore s b t ∧ (∀ s' : Fin w.D.nS, w.D.formed b < w.D.onset s') ∧
      ∃ r : ℝ, 0 < r ∧ HasDerivAt (w.D.m b) r t
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**On MATCH.** Clauses 1 and 3 of the English, and the deficit Lnuc + Lgrav < L in clause 2, match `Result`. Two parts go further than `Result`:
- Clause 2 adds that "an observer who infers the star's internal power from its surface would overestimate the nuclear burning rate, for example the neutrino output". Nothing in `Result` models an observer, an inference, or neutrinos. That sentence is an extra claim.
- Clause 3 says the hole's mass is "strictly increasing at t". `Result` only gives a positive derivative at the single point t (`HasDerivAt (m b) r t`, r > 0). That is not monotonicity on any interval. The wording is loose, so I answer NO.

**On FROM_WILD.** `Result` is the hypothesis unpacked through the modelling axioms, which makes it a restatement:
- The deficit comes straight from the axioms. `energy` says L = Lnuc + Lgrav + Σ (each in-core hole's accretion power). The hypothesis says 0 < L_acc. The axioms make every L_acc ≥ 0. So the energy-balance axiom plus "this term is positive" gives the deficit by definition.
- "Older than every star" is `Primordial` combined with the axiom `early`.
- dm/dt > 0 is the `growth` axiom with acc > 0, and acc > 0 is read off L_acc > 0.
- "In the core at t" is the capture clause evaluated at t.

None of the wild content is touched: abnormal evolution, slow consumption over long times, and final collapse to a sub-solar black hole. The capture-at-birth structure is used only to place the hole in the core at t. `Result` is weaker than the hypothesis: it drops capture and replaces "primordial" with "formed before every star". It adds no physics. The `demoW 0` counterexample only shows that the axioms don't already imply `Result`. It doesn't show that `Result` depends on the hypothesis in any non-trivial way. This is not worth keeping.

**On NOVELTY.** One search: "Hawking stars primordial black hole core accretion luminosity main sequence Bellinger Caplan". The source paper and its follow-ups already treat the idea that a primordial black hole in the core supplies part of a near-normal main-sequence star's luminosity while it accretes and grows:
- The source paper (arXiv 2312.07647, Ap&SS) builds an accretion model that sets the radiative efficiency and runs MESA models of these stars.
- Santarelli, Caplan and Bellinger (arXiv 2406.17052) find that some of these stars live out their full main-sequence lives because accretion is slow. Once the hole outshines the star, at about 10⁻⁶ solar masses, the star expands and fusion shuts off.

Sources:
- [arXiv 2312.07647 abstract](https://arxiv.org/abs/2312.07647v2)
- [Is there a black hole in the center of the Sun? (PDF)](https://arxiv.org/pdf/2312.07647)
- [ar5iv version](https://ar5iv.labs.arxiv.org/html/2312.07647)
- [Springer Ap&SS article](https://link.springer.com/article/10.1007/s10509-024-04270-1)
- [arXiv 2406.17052, Hawking stars in ultra-faint dwarfs](https://arxiv.org/html/2406.17052v2)
