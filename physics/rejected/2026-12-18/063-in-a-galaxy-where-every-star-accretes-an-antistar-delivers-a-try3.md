# In a Galaxy where every star accretes, an antistar delivers a minimum gamma-ray flux to every point in the Galaxy

- Hypothesis: #63 Antistars exist in our galaxy ([file](../../hypotheses/063-antistars-exist-in-our-galaxy.md), [Lean](../../formal/H063.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [063-in-a-galaxy-where-every-star-accretes-an-antistar-delivers-a-try3.lean](063-in-a-galaxy-where-every-star-accretes-an-antistar-delivers-a-try3.lean)

## Result
Suppose every star inside the Milky Way accretes ordinary interstellar matter at a rate of at least Ṁ > 0. Then some Milky Way star satisfies two bounds:

- Its annihilation gamma-ray luminosity is at least 2 f Ṁ c².
- Take any observer at a position x inside the Galaxy (‖x‖ ≤ R), and let d be the distance from x to that star. Then 4π d² · f Ṁ c²/(8π R²) ≤ L_γ. This means the inverse-square flux L_γ/(4π d²) is at least f Ṁ c²/(8π R²).

This lower bound on flux depends only on the accretion floor, the gamma fraction f and the radius R of the Galaxy. It does not depend on where the star is or where the observer is.

## How it follows from the hypothesis
1. The hypothesis gives a source s in the Milky Way with negative baryon number, so s is an antistar.
2. Because its baryon number is negative, the annihilation law takes the antimatter branch: L_γ(s) = 2 f Ṁ(s) c².
3. s is in the Galaxy, so the accretion floor gives Ṁ(s) ≥ Ṁ. Since f > 0 and c² > 0, this gives L_γ(s) ≥ 2 f Ṁ c².
4. For any observer with ‖x‖ ≤ R, the triangle inequality gives d = ‖x − pos s‖ ≤ ‖x‖ + ‖pos s‖ ≤ 2R, so d² ≤ 4R².
5. Then 4π d² · f Ṁ c²/(8π R²) ≤ 4π (2R)² · f Ṁ c²/(8π R²) = 2 f Ṁ c² ≤ L_γ(s).

## Why the hypothesis is needed
Accretion onto an ordinary star produces no annihilation light. Take a world with one ordinary star at the galactic centre that accretes 1 kg/s. Its gamma luminosity is 0, so the bound 2 f Ṁ c² ≤ L_γ fails for Ṁ = 1. The accretion floor alone cannot force any gamma-ray emission. That emission requires a Milky Way star made of antimatter.

```lean
/-- If every Milky Way star accretes ordinary matter at a rate of at least `Mdot > 0`, then some
Milky Way star has annihilation gamma luminosity at least `2 f Mdot c²`, and its gamma-ray flux
at every observer inside the Galaxy is at least `f Mdot c² / (8 π R²)` (stated with the
inverse-square denominator `4 π d²` cleared). -/
def Result (w : World) : Prop :=
  ∀ Mdot : ℝ, 0 < Mdot → (∀ s, w.inMilkyWay s → Mdot ≤ w.accretion s) →
    ∃ s, w.inMilkyWay s ∧
      2 * w.gammaFrac * Mdot * lightSpeed ^ 2 ≤ w.gammaLum s ∧
      ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ ≤ w.galRadius →
        4 * Real.pi * ‖x - w.pos s‖ ^ 2 *
            (w.gammaFrac * Mdot * lightSpeed ^ 2 / (8 * Real.pi * w.galRadius ^ 2))
          ≤ w.gammaLum s
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English matches Result. It reads "some Milky Way star" as Result's ∃ s with inMilkyWay, and gives both bounds. The flux bound is stated with 4πd² multiplied out, as in the Lean. Two small slips, neither a real overclaim: the title says "an antistar", but Result never says the star is anti (that comes only from the Hypothesis); and the phrase "flux L/(4πd²)" has no meaning at d = 0, which the multiplied-out form avoids.
- **FROM_WILD: NO.** The Hypothesis is used only to pick the `baryonNumber s < 0` branch of the `annihilation` field. Everything else comes from the model's built-in assumptions or from simple maths:
  - L_γ = 2fṀc² is assumed as a structure axiom (`annihilation`).
  - The accretion floor is a premise of Result.
  - The flux bound is the triangle inequality, d ≤ 2R, so 4πd²·fṀc²/(8πR²) ≤ 2fṀc².
  - The "primordial domain" part of the Hypothesis (eta(origin s) < 0) is never used. It is decorative, and `inherit` makes it redundant anyway.
  - The counterexample in "why the hypothesis is needed" only shows that the axiom has an `if` branch. No physics was derived.

  So Result just restates the modelling assumption "antimatter + accreted matter → annihilation light", plus a loose geometric bound. The 1/(8πR²) floor is also physically empty: it is the worst case over the whole Galaxy, so it says nothing usable about detectability.
- **NOVELTY: KNOWN.** Antistars glowing in gamma rays because they accrete interstellar matter is the starting idea of the cited constraint papers. Dupourqué, Tibaldo & von Ballmoos (2021) search the Fermi-LAT 4FGL catalogue for exactly this annihilation signal: 14 candidates, f < 0.2 at 95% for a 1 M☉ halo population. Earlier work gives an accretion luminosity L ~ 3×10³⁵ (M/M☉)² v₆⁻³. Berezhiani (2021) uses the same accretion-and-annihilation mechanism. Search used: "antistars Fermi LAT accretion annihilation gamma-ray luminosity Dupourque 2021".
- **Verdict:** not worth keeping. It is a trivial unpacking of a model axiom, and the physics is already in the literature.

Sources:
- [arXiv:2103.10073 (Dupourqué et al. 2021)](https://arxiv.org/abs/2103.10073)
- [arXiv:2106.11203 (Berezhiani 2021)](https://arxiv.org/pdf/2106.11203)
- [arXiv:1401.7258](https://arxiv.org/pdf/1401.7258)
- [arXiv:1808.08961](https://arxiv.org/pdf/1808.08961)
