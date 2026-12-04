# A star that captured a primordial hole emits more light than its nuclear and thermal power, and the excess requires a minimum hole mass in its core

- Hypothesis: #46 Some stars have black holes in their cores ([file](../../hypotheses/046-some-stars-have-black-holes-in-their-cores.md), [Lean](../../formal/H046.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [046-a-star-that-captured-a-primordial-hole-emits-more-light-than-try1.lean](046-a-star-that-captured-a-primordial-hole-emits-more-light-than-try1.lean)

## Result
Some star, at some moment of its life when it still looks like an ordinary main sequence star, has these two properties:

1. Its luminosity is strictly greater than its nuclear power plus the power it draws from its thermal and gravitational reservoir.
2. The excess, `L − Lnuc − Lgrav`, sets a lower limit on the total mass of black holes in its core:

   κ · (L − Lnuc − Lgrav) ≤ 4πGc · Σ (masses of the holes in the core)

In words: the star looks normal from outside but has a power budget that its stellar sources cannot cover. The missing light is a measure of a hidden mass, and that mass must be at least the Eddington mass for the excess.

## How it follows from the hypothesis
1. The hypothesis gives a star `s`, a primordial hole `b` captured at the star's birth, and a time `t` in the star's life. At `t` the star looks ordinary and `0 < Lacc b t`.
2. Capture at birth gives a time `tc ≤ birth s` after which the hole stays in the core until `stop s`. Since `birth s ≤ t ≤ stop s`, the hole is in the core at `t`.
3. Each accretion power `Lacc = eff · acc · c²` is a product of nonnegative factors. So every term in the energy balance's sum over core holes is nonnegative, and the whole sum is at least the term for `b`, which is `Lacc b t > 0`.
4. The energy balance says the luminosity equals `Lnuc + Lgrav` plus that sum. So `Lnuc + Lgrav < L` at `t`.
5. The same balance says the excess `L − Lnuc − Lgrav` equals the sum of accretion powers of the holes in the core.
6. Take each hole on its own. If it is in the core, the Eddington limit `Lacc ≤ 4πGc·m/κ`, multiplied by `κ > 0`, gives `κ·Lacc ≤ 4πGc·m`. If it is not in the core, both sides are zero.
7. Adding these inequalities over all holes and taking the constant factors out of the sums gives the mass bound.

## Why the hypothesis is needed
The modelling assumptions in `World` allow worlds with no accretion at all. In the toy world `demoW 0`, the accretion strength is zero, so `L = 1 = Lnuc + Lgrav` at every time. No star has a luminosity excess, and Result fails. Only a hole that is accreting inside a star's core can open a gap between the light and the stellar power sources. That is exactly what the hypothesis provides.

```lean
/-- Some ordinary-looking star shines more than its nuclear and thermal power supply,
and the excess is bounded by the Eddington luminosity of the total hole mass in its core. -/
def Result (w : World) : Prop :=
  ∃ (s : Fin w.D.nS) (t : ℝ), t ∈ Set.Icc (w.D.birth s) (w.D.stop s) ∧
    w.D.OrdinaryLooking s t ∧
    w.D.Lnuc s t + w.D.Lgrav s t < w.D.L s t ∧
    w.D.kappa * (w.D.L s t - w.D.Lnuc s t - w.D.Lgrav s t) ≤
      4 * Real.pi * w.D.G * w.D.c *
        ∑ b, Set.indicator {b | w.D.InCore s b t} (fun b => w.D.m b t) b
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**MATCH (NO).** The English headline says "a star that *captured a primordial hole* emits more light than its nuclear and thermal power." `Result` says nothing that strong. It only says that some star `s`, at some time `t`, looks ordinary, has `L > Lnuc + Lgrav`, and satisfies κ·(L − Lnuc − Lgrav) ≤ 4πGc·Σ(core hole masses). It does not say the star captured a hole, that any hole is primordial, or that the excess holds for the star's whole life rather than at one moment. So the headline adds properties that `Result` lacks. The body text is closer, but the claim as stated overstates the result.

**FROM_WILD (NO).** The wild part of the hypothesis is that the hole is primordial and was captured when the star was born. Neither does real work:
- `Primordial b` is never used in the derivation.
- `CapturedAtBirth` is used only to show that the hole is in the core at time `t`.
- The proof only needs one hole sitting in an ordinary-looking star's core with `0 < Lacc`, at a single time. A hole that formed late or was captured late would do just as well.

The rest of the result comes straight from the modelling assumptions:
- `World.energy` says the excess equals the sum of accretion powers. It is put in by hand.
- `World.eddington` gives the mass bound. Multiplying by κ and adding over holes is routine.
- The strict inequality `L > Lnuc + Lgrav` is just `0 < Lacc b t` passed through the energy balance.

So the result restates the model's assumptions (energy balance plus the Eddington limit) with one positive term put in. The "why needed" example (`demoW 0`) only shows that *some* accretion is needed, not capture of a primordial hole. The "minimum hole mass" is simply the definition of the Eddington mass, M ≥ κL/(4πGc).

**NOVELTY (KNOWN).** Capping the black hole's luminosity at the Eddington limit, and so its contribution to the star's light, is the standard setup in the Hawking-star papers themselves. Bellinger et al. (2023) apply the Eddington limit at all masses. Caplan et al. (2024) take the black hole's luminosity as the smaller of the convection-limited Bondi value and the Eddington value. A later paper (arXiv 2606.02726) even argues that the Eddington limit may not apply in stellar cores, which further weakens a result built on it. Splitting a star's power into nuclear, gravitational and accretion parts is ordinary textbook stellar physics.

Search: "Hawking stars primordial black hole core accretion luminosity Eddington limit Bellinger Caplan".

Sources:
- [arXiv 2312.07647 (Bellinger, Caplan et al.)](https://arxiv.org/abs/2312.07647) / [ar5iv](https://ar5iv.labs.arxiv.org/html/2312.07647)
- [arXiv 2406.17052 (Hawking stars in ultra-faint dwarfs)](https://arxiv.org/html/2406.17052v2)
- [arXiv 2606.02726 (Accretion of PBHs in stellar interiors)](https://arxiv.org/pdf/2606.02726)
- [arXiv 2312.06782](https://web3.arxiv.org/pdf/2312.06782)
- [arXiv 1906.05950](https://arxiv.org/pdf/1906.05950)

Verdict: not worth keeping.
