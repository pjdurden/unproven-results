# A galactic gamma-ray ceiling caps the accretion rate of some Milky Way star

- Hypothesis: #63 Antistars exist in our galaxy ([file](../../hypotheses/063-antistars-exist-in-our-galaxy.md), [Lean](../../formal/H063.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [063-a-galactic-gamma-ray-ceiling-caps-the-accretion-rate-of-some-try3.lean](063-a-galactic-gamma-ray-ceiling-caps-the-accretion-rate-of-some-try3.lean)

## Result
Let L be any upper bound on the total annihilation gamma-ray luminosity of all sources inside the Milky Way. Then at least one Milky Way star accretes interstellar matter at a rate of at most L / (2 f c²). Here f is the fraction of annihilation energy that comes out as gamma rays, and c is the speed of light.

For example, a Fermi-type upper limit on the galaxy's annihilation glow becomes a hard upper limit on how fast some star in the galaxy can take in matter. If the sky is silent (L = 0), some star must accrete nothing at all. Ordinary stars always sweep up some interstellar gas, so the antistar would have to sit in an almost empty environment.

## How it follows from the hypothesis
1. The hypothesis gives a source s that lies inside the Milky Way and has negative baryon number.
2. Every source has non-negative gamma luminosity. For an antistar the luminosity is 2·f·Ṁ·c², with f > 0, Ṁ ≥ 0 and c² ≥ 0. For an ordinary star it is 0.
3. Every term is non-negative, so the luminosity of s is at most the sum over all Milky Way sources. That sum is at most L.
4. Because s is made of antibaryons, the annihilation law gives its luminosity exactly. So 2·f·Ṁ(s)·c² ≤ L.
5. The factor 2·f·c² is strictly positive. Dividing by it gives Ṁ(s) ≤ L / (2 f c²), and s is the required star.

## Why the hypothesis is needed
If there is no antistar, nothing annihilates. The galaxy's gamma luminosity is then 0 whatever the accretion rates are. The counter-world below has one ordinary star inside the galaxy that accretes 1 kg/s and has gamma luminosity 0. The bound L = 0 holds there, but no Milky Way star has accretion ≤ 0, so the Result fails. The gamma-ray budget only constrains accretion because infalling matter annihilates on an antimatter surface, and only the hypothesis provides such a surface.

```lean
/-- Total annihilation gamma-ray luminosity of the sources inside the Milky Way (W). -/
def World.galGamma (w : World) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s : Fin w.nSrc => ‖w.pos s‖ ≤ w.galRadius), w.gammaLum s

/-- Any upper bound L on the Milky Way's total annihilation gamma luminosity forces some
Milky Way star to accrete at most L / (2 f c²). -/
def Result (w : World) : Prop :=
  ∀ L : ℝ, w.galGamma ≤ L →
    ∃ s : Fin w.nSrc, w.inMilkyWay s ∧
      w.accretion s ≤ L / (2 * w.gammaFrac * lightSpeed ^ 2)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**Match.** The headline and the "Result" paragraph match the Lean statement: for every L ≥ galGamma, some Milky Way source has accretion ≤ L/(2fc²). But the illustrative paragraph claims more than that. It says "the antistar would have to sit in an almost empty environment." Result only says that *some* star in the Milky Way satisfies the bound. It does not say that star is the antistar, and the existential quantifier hides that the witness is the antistar. The step "ordinary stars always sweep up gas, so…" also uses a premise that is not in the model. In the model, ordinary stars can have any accretion rate ≥ 0. Because the English draws conclusions that Result does not state, this is a NO.

**From the wild part.** The proof only uses the hypothesis to pick out one antistar s. Everything after that comes from the modelling axiom `annihilation` (L_γ = 2fṀc² when baryonNumber < 0), plus the facts that a sum of nonnegative terms bounds each term and that you can divide by a positive constant. The "wild" content of the hypothesis is just existence, and here it does nothing beyond supplying a witness for the axiom. The counter-world only shows that the axiom gives no constraint when no antistar exists, which is by design. That is decorative use. The physics is a one-line rearrangement of the assumed luminosity law, not a consequence of antistars existing. Two more problems:
- The `eta` conjunct in the Hypothesis is redundant, because `inherit` already implies it.
- The Result is weakened to "∃ some star." For any realistic L it is trivially satisfied by any low-accretion star.

**Novelty.** Turning a gamma-ray flux limit into a constraint on how fast an antistar accretes (Bondi–Hoyle accretion of interstellar matter followed by p–p̄ annihilation) is exactly the method in Dupourque et al. 2021. They used it the other way round, to bound how common antistars are from 4FGL-DR2. Steigman and the Bambi–Dolgov line of work did this earlier. I found nothing new here.

Search: "antistar accretion annihilation gamma-ray luminosity upper limit Fermi Dupourque 2021"

Sources:
- [arXiv:2103.10073 (Dupourque et al. 2021)](https://arxiv.org/abs/2103.10073)
- [PRD 103, 083016](https://link.aps.org/doi/10.1103/PhysRevD.103.083016)
- [APS Physics synopsis](https://physics.aps.org/articles/pdf/10.1103/Physics.14.s50)
- [arXiv:1401.7258 (Antimatter constraints from gamma-ray astronomy)](https://arxiv.org/pdf/1401.7258)
- [astro-ph/0007180 (Can we really rule out antistars?)](https://arxiv.org/pdf/astro-ph/0007180)
