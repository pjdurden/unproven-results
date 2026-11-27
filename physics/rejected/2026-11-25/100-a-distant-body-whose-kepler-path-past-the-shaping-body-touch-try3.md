# A distant body whose Kepler path past the shaping body touches it does so at light speed, with tiny angular momentum and an almost exactly radial orbit

- Hypothesis: #100 Planet Nine is a primordial black hole ([file](../../hypotheses/100-planet-nine-is-a-primordial-black-hole.md), [Lean](../../formal/H100.lean))
- Date: 2026-11-25
- Status: REJECTED
- Lean: [100-a-distant-body-whose-kepler-path-past-the-shaping-body-touch-try3.lean](100-a-distant-body-whose-kepler-path-past-the-shaping-body-touch-try3.lean)

## Result

Take any body `j` that shapes the distant orbits and any of the observed distant small bodies `i`. Use their actual present separation and relative velocity, and follow the relative two-body Newtonian path (`Coast`) backward or forward for any length of time. Suppose that path at some time `t` comes within the body's radius. Then:

1. **Contact speed.** The contact speed `V` satisfies `c² ≤ V² + 2Gm/d`, where `d` is the present separation. The deficit `2Gm/d` is tiny unless the two are already nearly touching.
2. **Angular momentum.** The present relative specific angular momentum `L` satisfies `L² ≤ (40 G M_Earth/c)² (1 + 8W/c²)`, where `W = G(M_Sun + 20 M_Earth)/r_Neptune`.
3. **Shape.** The present relative eccentricity is at most `1 + 16W/c²`.

With Solar System values, `16W/c²` is about 5e-9. The bound in (2) is about 5e7 m²/s, so an object approaching at 1 km/s must be aimed within about 53 km of the centre of a body of up to twenty Earth masses. For an unbound path, eccentricity `e` corresponds to a turning angle `2 arcsin(1/e)`, so (3) describes a path that turns back within about 0.012 degrees of exact reversal. These numerical readings are illustrations; the Lean statement consists of the three inequalities.

The path is the Newtonian two-body path set by present data. Tides from the Sun and known planets are not included along it, and no relativistic correction is made near contact.

## How it follows from the hypothesis

1. Along a two-body path the energy has derivative zero (`dE`).
2. The Gram determinant `|y|²|v|² - (y·v)²`, which is the squared angular momentum, also has derivative zero (`dG`). Both are therefore constant on the interval (`const_of`).
3. Algebra gives `e² = 1 + 2 E L²/μ²` with `μ = Gm` (`ecc_sq`).
4. The capture clause says the body is bound and beyond Neptune now. Each distant body is also bound and beyond Neptune. So each has squared speed at most `2W` (`speed_le`), using the mass cap of twenty Earth masses. Their squared relative speed is at most `8W`, and the relative energy is at most `4W`.
5. At contact the distance `r` is at most `R`, and the black hole clause gives `R ≤ 2μ/c²`. So `2μ/r ≥ c²`, and energy conservation gives claim 1.
6. At contact `L² ≤ 2Er² + 2μr`. Inserting `r ≤ 2μ/c²`, `E ≤ 4W` and the mass cap gives claim 2.
7. Inserting the same inequality in the eccentricity identity gives `e ≤ 1 + 2Er/μ` when `E ≥ 0`, and `e ≤ 1` otherwise. With `r/μ ≤ 2/c²` this gives claim 3 (`touch`).
8. The uniqueness clause extends this to every shaping body.

## Why the hypothesis is needed

The proof `needs_strong` keeps the body's motion, mass, capture, primordial origin and unique shaping role, and changes only its radius, so that it is no longer inside its Schwarzschild radius. The motion cannot detect this change. In that world a distant body rests against the surface at relative speed zero, and claim 1 fails. The other parts of the hypothesis therefore do not suffice without the black hole clause.

```lean
/-- Squared specific angular momentum of the relative state, as a Gram determinant. -/
def gram (y v : E3) : ℝ := ‖y‖ ^ 2 * ‖v‖ ^ 2 - (inner ℝ y v) ^ 2

/-- Relative Newtonian two-body path around a mass with parameter `μ`, on an interval
containing time zero (the present), never through the exact centre. -/
def Coast (μ : ℝ) (y v : ℝ → E3) (lo hi : ℝ) : Prop :=
  lo ≤ 0 ∧ 0 ≤ hi ∧ ∀ t ∈ Set.Icc lo hi,
    y t ≠ 0 ∧ HasDerivAt y (v t) t ∧ HasDerivAt v (-(μ • pull (y t))) t

/-- If the two-body path fixed by the present relative state of a distant small body and a
shaping body ever touches the shaping body, then the contact is at light speed up to the
present binding term, the angular momentum is tiny, and the eccentricity barely exceeds one. -/
def Result (w : World) : Prop :=
  ∀ j, Shapes w j → ∀ i, ∀ (y v : ℝ → E3) (lo hi : ℝ),
    Coast (w.S.G * w.S.mass j) y v lo hi →
    y 0 = w.actual.tpos i w.S.now - w.actual.bpos j w.S.now →
    v 0 = w.actual.tvel i w.S.now - w.actual.bvel j w.S.now →
    ∀ t ∈ Set.Icc lo hi, ‖y t‖ ≤ w.S.radius j →
      w.S.c ^ 2 ≤ ‖v t‖ ^ 2 + 2 * (w.S.G * w.S.mass j) / ‖y 0‖ ∧
      gram (y 0) (v 0) ≤ (40 * (w.S.G * w.S.earthMass) / w.S.c) ^ 2 *
        (1 + 8 * (w.S.G * (w.S.sunMass + 20 * w.S.earthMass) / w.S.neptune) / w.S.c ^ 2) ∧
      ‖eccVec (w.S.G * w.S.mass j) (y 0) (v 0)‖ ≤
        1 + 16 * (w.S.G * (w.S.sunMass + 20 * w.S.earthMass) / w.S.neptune) / w.S.c ^ 2
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN

NOTES:

**MATCH.** The numbered list restates the three Lean inequalities correctly. The numbers also check: 40GM_E/c ≈ 5.3e7 m²/s gives 53 km at 1 km/s, and e−1 ≤ 5e-9 gives about 0.0115°. The headline and some readings claim more than `Result` does:
- **Orbit shape.** "An almost exactly radial orbit" is not proved. Lean gives only an upper bound on e and an absolute upper bound on L. A circular two-body path of radius r ≤ R ≤ 2Gm/c² has e = 0. It satisfies all three inequalities and is not radial. Nothing in `Result` excludes a present separation that small. The only lower bound on e comes from adding a large-separation assumption that Lean does not have.
- **Contact speed.** "Does so at light speed" is not proved without a condition on d. Lean says c² ≤ V² + 2Gm/d. In the circular example V² = Gm/r, which can be as low as c²/2 at r = 2Gm/c². If d ≤ 2Gm/c², claim 1 holds trivially for any V, including V = 0. The body text admits the deficit, but the headline does not. The headline also omits that there is no upper bound on V, so V may exceed c in this Newtonian model.
- **Turning angle.** The near-reversal reading holds only for unbound paths (e > 1). For e ≤ 1 the statement restricts nothing about the shape.

**FROM_WILD.** The result rests on textbook Newtonian mechanics.
- **What the proof uses.** It needs conservation of energy and angular momentum on a Kepler path, e² = 1 + 2EL²/μ², and r ≤ R ≤ 2Gm/c². Claim 1 is the old statement that the Newtonian escape speed at the Schwarzschild radius is c, plus energy conservation. Claims 2 and 3 are the standard loss-cone estimate L² ≈ 2GMr for a near-parabolic orbit, with r set to 2GM/c² and a crude bound on E.
- **Which clauses matter.** The compactness clause is a one-line substitution of a definition. The mass cap only sets the constant. The capture clause contributes only "bound and beyond Neptune now", and its former unbound state is unused. `IsPrimordial` is unused. `Shapes` is used only to pick out j through uniqueness, so clustering and the counterfactual history play no part. Any bound body with R ≤ 2Gm/c² and m ≤ 20 M_Earth gives the same result, whether or not it is primordial, captured, or shaping orbits.
- **The `needs_strong` control.** It shows that R ≤ 2Gm/c² cannot be dropped for claim 1. That shows only that a compactness bound is needed for a compactness conclusion. It does not show that the Planet Nine hypothesis does any work.
- **Physical validity.** The Newtonian path is extrapolated to the horizon, where it fails. The relativistic capture threshold is L ≈ 4GM/c, twice the Newtonian 2GM/c. With the 20 M_Earth cap, 40GM_E/c is the Newtonian value, so an actual 20 M_Earth black hole captures objects that claim 2 would exclude. Tides and disruption before contact are also ignored. The "contact at light speed" reading follows from a model used outside its domain.

**NOVELTY.** I found no paper stating this exact three-inequality package for distant bodies and Planet Nine. The content is a direct instantiation of known results, so I mark it KNOWN. These judgements rest on search summaries; I did not read the papers in full. I ran three searches:
1. *Planet Nine black hole, small-body impacts and flares.* Siraj and Loeb already treat small bodies falling onto a Planet Nine black hole, through accretion flares testable with LSST: https://arxiv.org/abs/2005.12280 . Popular coverage: https://www.universetoday.com/articles/if-planet-9-is-a-primordial-black-hole-we-might-be-able-to-see-flares-when-it-consumes-comets
2. *Loss-cone angular momentum and capture by a black hole.* The summary gave L ≈ √(2GMR_p) for near-parabolic Newtonian orbits, L² ≈ 2GMr_lc for grazing a capture sphere, and a critical L of about 4GM/c for Schwarzschild. It did not tie each formula to a single link. The returned papers included https://arxiv.org/pdf/1301.3150 , https://pdf.arxiv.org/pdf/1307.3268 and https://arxiv.org/pdf/2003.08953 . No returned source used the "escape speed equals c" framing. That part is from general knowledge (the Michell dark-star argument).
3. *Distant-body collision with a Planet Nine black hole.* Nothing specific turned up. Background is the hypothesis paper: https://arxiv.org/abs/1909.11090

**Verdict:** not worth keeping.
