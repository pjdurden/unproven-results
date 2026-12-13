# An ordinary-looking star that radiates more than its nuclear and gravothermal power, with the excess capped by its own Eddington luminosity

- Hypothesis: #46 Some stars have black holes in their cores ([file](../../hypotheses/046-some-stars-have-black-holes-in-their-cores.md), [Lean](../../formal/H046.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [046-an-ordinary-looking-star-that-radiates-more-than-its-nuclear-try1.lean](046-an-ordinary-looking-star-that-radiates-more-than-its-nuclear-try1.lean)

## Result
Some star, at some moment of its life when it looks like an ordinary main sequence star, has a luminosity excess. Its surface luminosity is strictly larger than its nuclear power plus the power drawn from its thermal and gravitational reservoir. So an energy audit of the star would come up short, even though its radius and brightness look normal. The excess is also bounded. Multiplied by the opacity, it is at most the number of holes times 4πGc times the star's current mass. In other words, it can never exceed n_H Eddington luminosities of the star itself.

The result mentions no black holes at all. It is a statement about the stellar energy budget that you could test in principle.

## How it follows from the hypothesis
1. Unpack the hypothesis. It gives a star s, a hole b, and a time t in the stellar phase. At t the star looks ordinary and 0 < L_acc(b,t).
2. The hole was captured at a time t_c ≤ birth ≤ t and stays in the core until the star stops. So the hole is in the core at t.
3. Every accretion power is nonnegative, because the efficiency, the accretion rate and c² are all nonnegative. So every term of the indicator sum in the energy balance is nonnegative.
4. Energy balance: L − L_nuc − L_grav is exactly the indicator sum over holes in the core. Because b is in the core, its term equals L_acc(b,t) > 0. That term is at most the whole sum, so the excess is positive.
5. Bound each term of the sum:
   - For a hole in the core, the Eddington bound and m < M give at most 4πGcM/κ.
   - For any other hole the term is 0, which is also at most 4πGcM/κ because M > 0.
6. Adding the n_H terms gives (excess) ≤ n_H · 4πGcM/κ. Multiplying by κ > 0 gives the stated bound.

## Why the hypothesis is needed
The frozen toy world `demoW 0` satisfies every modelling assumption. In it, L = 1, L_nuc = 1 and L_grav = 0 at all times. The excess is therefore 0 for every star at every time, so no star outshines its nuclear and gravothermal sources there. The positive excess comes only from an accreting hole that sits in the core while the star looks ordinary, which is exactly what the hypothesis adds.

```lean
/-- Luminosity not accounted for by nuclear burning or the thermal and gravitational reservoir. -/
def Excess (w : World) (s : Fin w.D.nS) (t : ℝ) : ℝ :=
  w.D.L s t - w.D.Lnuc s t - w.D.Lgrav s t

def Result (w : World) : Prop :=
  ∃ (s : Fin w.D.nS) (t : ℝ), t ∈ Set.Icc (w.D.birth s) (w.D.stop s) ∧
    w.D.OrdinaryLooking s t ∧ 0 < Excess w s t ∧
    w.D.kappa * Excess w s t ≤
      (w.D.nH : ℝ) * (4 * Real.pi * w.D.G * w.D.c * w.D.M s t)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The core of the English matches the Lean. Some star, at some time t while it looks ordinary, has Excess > 0, and κ·Excess ≤ n_H·4πGcM at that same t. Two parts claim more than the Lean does:
  - "It can never exceed n_H Eddington luminosities" reads as a bound for all times. Result only bounds the excess at the one time t it picks.
  - "The result mentions no black holes at all" and "you could test in principle" are wrong or editorial. Result is stated in terms of n_H, the number of holes. And "Excess" is built from L_nuc and L_grav, which only the model defines. Outside the Sun's neutrino flux, nobody can measure them directly.

  Since I'm unsure, the answer is NO.
- **FROM_WILD.** The Result does not rest on the wild part of the hypothesis.
  - **The positive excess holds by definition.** The `energy` axiom says L = L_nuc + L_grav + Σ over in-core holes of L_acc. So Excess > 0 just says some hole in the core is accreting. Read through that axiom, Result is a restatement of the hypothesis.
  - **The wild parts go unused.** Primordial, the not-in-core-at-onset condition of CapturedAtBirth, and L_acc < L are thrown away. The proof only needs "some hole is in the core at t and L_acc > 0." That is a much weaker claim, and an ordinary black hole sinking into a star later would satisfy it too. The "captured at birth" and "primordial" content is decoration.
  - **The bound comes only from the modelling assumptions.** It follows from `eddington`, `m_lt` and M > 0, and needs no hypothesis at all. It is also very loose: the star's Eddington luminosity times the number of holes. Real Eddington luminosities are around 3×10⁴ L☉ per solar mass, so for a sunlike star the bound gives no observational constraint.
  - **The counterexample world proves nothing.** `demoW 0` only shows that a model with no accretion has no excess, which is trivially true.
- **NOVELTY.** The idea is known. A star partly powered by Eddington-limited or sub-Eddington accretion onto a central hole is Hawking's 1971 proposal. Bellinger et al. 2023 built evolution models of such "Hawking stars," using Bondi/sound-speed-limited accretion and an Eddington-limited regime. Caplan, Bellinger & Santarelli 2023 (arXiv:2312.07647) treat capture rates and radiative efficiency. Their conclusion is that the Sun probably has no hole. A 2024 follow-up studies how long Hawking stars live. "Luminosity excess over nuclear plus gravothermal, capped by Eddington" is standard energy bookkeeping in those papers. Search used: "Hawking stars primordial black hole stellar core accretion luminosity Eddington limit Bellinger Caplan 2023".
- **Verdict.** Not worth keeping. The Result is the energy-balance axiom applied to the hypothesis, plus a trivial bound that follows from the assumptions alone.

Sources:
- [Caplan, Bellinger & Santarelli, arXiv:2312.07647](https://arxiv.org/abs/2312.07647)
- [Bellinger et al., Solar evolution models with a central black hole (arXiv:2312.06782)](https://arxiv.org/html/2312.06782v1)
- [Hawking star lifetimes (arXiv:2406.17052)](https://pdf.arxiv.org/pdf/2406.17052)
- [Bellinger et al., Astrophysics and Space Science 2024 (Springer)](https://link.springer.com/content/pdf/10.1007/s10509-024-04270-1.pdf)
