# An antistar puts a floor on the annihilation gamma-ray flux reaching any observer

- Hypothesis: #63 Antistars exist in our galaxy ([file](../../hypotheses/063-antistars-exist-in-our-galaxy.md), [Lean](../../formal/H063.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [063-an-antistar-puts-a-floor-on-the-annihilation-gamma-ray-flux-try3.lean](063-an-antistar-puts-a-floor-on-the-annihilation-gamma-ray-flux-try3.lean)

## Result
Suppose every Milky Way source accretes ordinary interstellar matter at a rate of at least Ṁ_min. Take any observer at position o who is not sitting on a source. Then some Milky Way source delivers an annihilation gamma-ray flux at o of at least

  F_min = f · Ṁ_min · c² / (2π (‖o‖ + R_gal)²).

The flux from source s is L_γ(s) / (4π d²), where d is the distance from o to s. Lengths are in kpc and luminosities in W. The floor depends only on three things: the observer's distance from the galactic centre, the size of the Galaxy and the minimum accretion rate. It does not depend on where the antistar is or how many antistars there are. Read the other way, it is a test that can rule the hypothesis out. Inside this model, a gamma-ray survey with a known Ṁ_min that finds no source above F_min rules out the hypothesis.

## How it follows from the hypothesis
1. The hypothesis gives a source s in the Milky Way whose baryon number is below zero, so s is an antistar.
2. Because baryonNumber s < 0, the `annihilation` law takes its nonzero branch: L_γ(s) = 2 f Ṁ(s) c². For an ordinary star this branch gives zero.
3. Being in the Milky Way means ‖pos s‖ ≤ R_gal. The triangle inequality ‖o − pos s‖ ≤ ‖o‖ + ‖pos s‖ then gives 0 < d ≤ ‖o‖ + R_gal. Here d > 0 because the observer is not at a source.
4. A short inequality (`flux_floor`) finishes the proof. It uses f > 0, c² > 0, Ṁ(s) ≥ 0 and Ṁ_min ≤ Ṁ(s), and it needs no assumption on the sign of Ṁ_min. Write D = ‖o‖ + R_gal. The inequality shows Ṁ_min d² ≤ Ṁ(s) D², using the split Ṁ(s)(D² − d²) + (Ṁ(s) − Ṁ_min)d² ≥ 0. Therefore f Ṁ_min c² / (2π D²) ≤ 2 f Ṁ(s) c² / (4π d²).

## Why the hypothesis is needed
Take a world with one ordinary star at the galactic centre that accretes 1 kg/s, with f = 1 and R_gal = 1. Every modelling assumption holds. The star is ordinary, so `annihilation` gives L_γ = 0, and the flux at any observer o ≠ 0 is 0. With Ṁ_min = 1, the floor f Ṁ_min c² / (2π(‖o‖+1)²) is strictly positive, so the Result fails. The guaranteed gamma-ray floor exists only because some Milky Way source is made of antimatter.

```lean
/-- Annihilation gamma-ray flux received at position `o` from source `s` (W per kpc²). -/
def World.gammaFlux (w : World) (o : EuclideanSpace ℝ (Fin 3)) (s : Fin w.nSrc) : ℝ :=
  w.gammaLum s / (4 * Real.pi * dist o (w.pos s) ^ 2)

/-- If every Milky Way source accretes at least `Mmin`, then any observer not located on a
source receives, from some Milky Way source, gamma flux at least
`f · Mmin · c² / (2π (‖o‖ + R_gal)²)`. -/
def Result (w : World) : Prop :=
  ∀ (Mmin : ℝ) (o : EuclideanSpace ℝ (Fin 3)),
    (∀ s, w.inMilkyWay s → Mmin ≤ w.accretion s) →
    (∀ s, o ≠ w.pos s) →
    ∃ s, w.inMilkyWay s ∧
      w.gammaFlux o s ≥
        w.gammaFrac * Mmin * lightSpeed ^ 2 / (2 * Real.pi * (‖o‖ + w.galRadius) ^ 2)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**Match.** The English text says what Result says. Result quantifies over Ṁ_min and over any observer o who is not at a source. Given an accretion floor on Milky Way sources, it promises some Milky Way source whose flux is at least f·Ṁ_min·c²/(2π(‖o‖+R)²). The line "a survey finding no source above F_min rules out the hypothesis" is just the contrapositive inside the model, so it claims nothing extra. Two small problems:
- If Ṁ_min ≤ 0 the floor is ≤ 0 and the statement is vacuous.
- The units are mixed. The c² in the bound is in m²/s² but distances are in kpc, so "W per kpc²" only works as an abstract convention.

**From the wild part.** The Result does fail without the hypothesis, as the plainWorld-style counterexample shows. But the hypothesis is used only by instantiation. The proof takes the witness antistar and plugs it into the `annihilation` field, which already encodes L_γ = 2fṀc² for any star with negative baryon number. All the physics was written into the model as an axiom. What remains is the inverse-square law plus the triangle inequality d ≤ ‖o‖+R_gal.

So the theorem reads: "if an antistar exists, and antistars annihilate the matter they accrete (by axiom), then you can see it." That is the axiom applied to the hypothesis's witness, with a loose geometric bound on top. It adds nothing beyond its inputs.

Other weaknesses:
- The bound uses the worst-case distance across the whole Galaxy, (‖o‖+R_gal)². With R ≈ 15 kpc that makes it far too weak to compare with real data.
- There is no Bondi–Hoyle accretion model, no distribution of interstellar gas density, and no spectral shape, which is exactly what real limits rely on.
- The "floor" is only as good as an unjustified Ṁ_min.

**Novelty.** This is the standard reasoning behind the cited source. Dupourqué, Tibaldo and von Ballmoos (2021) model an antistar's gamma-ray emission as annihilation of accreted interstellar gas (spectrum peaking near 70 MeV). They then use the 10-year Fermi LAT point-source catalog to bound the antistar fraction. The Bondi–Hoyle estimate of antistar gamma luminosity, which is sharper than this Result, already appears in a 2014 review.

**Verdict.** Not worth keeping. It matches its English description, but it is a trivial instantiation of a modelling axiom and is weaker than the published version.

Sources:
- [arXiv:2103.10073 (Dupourqué et al. 2021)](https://arxiv.org/abs/2103.10073)
- [Full text PDF](https://www.arxiv.org/pdf/2103.10073)
- [APS Physics synopsis](https://physics.aps.org/articles/pdf/10.1103/Physics.14.s50)
- [Physics World coverage](https://physicsworld.com/?p=94541)
- [arXiv:1401.7258 (antimatter constraints from gamma-ray astronomy, Bondi–Hoyle luminosity)](https://arxiv.org/pdf/1401.7258)
- [arXiv:astro-ph/0007180 (Foschini 2000)](https://arxiv.org/abs/astro-ph/0007180)
- [HEASARC picture of the week on antistars](https://heasarc.gsfc.nasa.gov/docs/objects/heapow/archive/stars/antistars_fermi.html)
