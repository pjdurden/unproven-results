# A captured primordial hole makes an ordinary-looking star outshine its own reserves, and the hole has grown since collapse began

- Hypothesis: #46 Some stars have black holes in their cores ([file](../../hypotheses/046-some-stars-have-black-holes-in-their-cores.md), [Lean](../../formal/H046.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [046-a-captured-primordial-hole-makes-an-ordinary-looking-star-ou-try3.lean](046-a-captured-primordial-hole-makes-an-ordinary-looking-star-ou-try3.lean)

## Result
Some star, at some moment of its stellar life, has all of these properties at once:
1. It looks like a main sequence star of its mass.
2. It has a black hole inside its core.
3. Its nuclear power plus the power drawn from its thermal and gravitational reserves is strictly less than the luminosity seen at its surface. Those two internal sources alone cannot account for the observed light.
4. That hole is strictly heavier now than it was when the parent cloud began to collapse.

## How it follows from the hypothesis
1. The hypothesis gives a star s, a primordial hole b that was captured at birth, and a time t in [birth, stop]. At t the star looks ordinary and 0 < Lacc(b,t) < L(s,t).
2. Capture at birth gives a time tc ≤ birth such that the hole is in the core for every time in [tc, stop]. Since t ≥ birth ≥ tc, the hole is in the core at t.
3. Accretion power is never negative, because eff, acc and c² are all non-negative. So every term in the indicator sum of the energy balance is non-negative. Because b is in the core, its term equals Lacc(b,t). The whole sum is therefore at least Lacc(b,t) > 0. Putting this into the energy balance gives Lnuc + Lgrav < L.
4. Lacc(b,t) = eff·acc·c² > 0 forces acc(b,t) > 0. With eff < 1, the hole's growth rate at t is (1 − eff)·acc > 0.
5. Primordial means formed ≤ tEarly, and tEarly < onset < birth ≤ t, so formed < onset < t. On (formed, ∞) the hole's mass has the derivative (1 − eff)·acc ≥ 0. By the monotonicity theorem it is non-decreasing there.
6. Suppose m(t) ≤ m(onset). Monotonicity then makes m constant on [onset, t]. On that interval its one-sided derivative at t would be 0, because derivatives are unique on Icc. Step 4 says that derivative is positive, so this is a contradiction. Hence m(onset) < m(t).

## Why the hypothesis is needed
The clause that the star's internal power falls short of its luminosity holds only if some hole in the core is actively accreting. In the model world `demoW 0` every modelling axiom holds, but the hole has zero accretion. There Lnuc + Lgrav = 1 = L, so Result fails.

```lean
def Result (w : World) : Prop :=
  ∃ (s : Fin w.D.nS) (b : Fin w.D.nH) (t : ℝ),
    t ∈ Set.Icc (w.D.birth s) (w.D.stop s) ∧ w.D.OrdinaryLooking s t ∧
      w.D.InCore s b t ∧ w.D.Lnuc s t + w.D.Lgrav s t < w.D.L s t ∧
        w.D.m b (w.D.onset s) < w.D.m b t
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**MATCH.** The four numbered items under "## Result" match `Result` exactly: an ordinary-looking star at some t in [birth, stop], a hole in the core at t, Lnuc + Lgrav < L, and m(onset) < m(t). The headline says more than that. It says "A *captured primordial* hole makes…", but `Result` says nothing about the hole being primordial or captured at birth, and nothing about b being formed before tEarly. `Result` only needs some hole in the core at time t. "Makes" also implies causation, which the statement doesn't contain. The English claims more than `Result` does, so this is NO.

**FROM_WILD.** The derivation uses the wild part of the hypothesis only trivially. Each conclusion comes from a modelling axiom plus the bare fact 0 < Lacc:
- **Ordinary-looking:** copied directly from the hypothesis.
- **In the core at t:** CapturedAtBirth only supplies membership at t, which is a weak use. Any hole in the core at t would do.
- **Lnuc + Lgrav < L:** this is the `energy` axiom. L is *defined* as the sum of nuclear, thermal and accretion power, so a positive accretion term makes L exceed the other two automatically. Calling that "the star outshines its reserves" relabels the bookkeeping axiom.
- **m(onset) < m(t):** this follows from the `growth` axiom (dm/dt = (1−eff)·acc ≥ 0, and > 0 at t) plus formed < onset. Primordial is used only to get formed < onset. A hole formed any time before the cloud collapses would do the same.

The "why needed" witness `demoW 0` sets accretion to zero. That shows `Result` depends on *accretion being nonzero*, not on the hole being primordial or captured at birth. A non-primordial hole that wanders into the core and accretes gives the same `Result`. The physics is "an accreting hole in a star adds luminosity and gains mass," which holds by construction in the model. It is a weakened restatement of the hypothesis, not a consequence of what makes it wild.

**NOVELTY.** This is the definition of a Hawking star in the source paper and its follow-ups: a star "partially powered by accretion luminosity" from a core black hole that grows by accretion. The follow-up on ultra-faint dwarf galaxies follows the hole's growth until it becomes significant. Search used: "Hawking stars primordial black hole star core accretion luminosity growth Bellinger Caplan". Sources:
- [arXiv:2312.07647 (Caplan, Bellinger, Santarelli, "Is there a black hole in the center of the Sun?")](https://arxiv.org/abs/2312.07647)
- [ar5iv HTML of 2312.07647](https://ar5iv.labs.arxiv.org/html/2312.07647)
- [Springer Ap&SS version](https://link.springer.com/article/10.1007/s10509-024-04270-1)
- [arXiv:2406.17052 (Sub-Chandrasekhar BHs and red stragglers via Hawking stars in ultra-faint dwarfs)](https://arxiv.org/html/2406.17052v2)

**Verdict:** not worth keeping. The headline overstates the result, and the result itself is the model's own energy and growth bookkeeping plus the assumption that accretion is positive.
