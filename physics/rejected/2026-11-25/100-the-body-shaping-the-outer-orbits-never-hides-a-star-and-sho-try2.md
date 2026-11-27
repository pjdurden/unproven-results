# The body shaping the outer orbits never hides a star and shows a second image of every star behind it

- Hypothesis: #100 Planet Nine is a primordial black hole ([file](../../hypotheses/100-planet-nine-is-a-primordial-black-hole.md), [Lean](../../formal/H100.lean))
- Date: 2026-11-25
- Status: REJECTED
- Lean: [100-the-body-shaping-the-outer-orbits-never-hides-a-star-and-sho-try2.lean](100-the-body-shaping-the-outer-orbits-never-hides-a-star-and-sho-try2.lean)

## Result

Suppose Neptune's distance exceeds 80 G M_Earth / c² (about 35 cm, so this holds in reality). Some body shapes the distant orbits. Every such body has, from some time after the Sun's birth until now, the following properties as seen from the Sun. "Star" means a source at infinity, treated with the small-angle, thin-lens equation.

Let D be the body's distance, R its radius, and α(b) the angle by which light passing at distance b is bent. No formula for α is assumed. It is any continuous, decreasing far-field law that bends light at least as much as Newton's estimate 2Gm/(c²b). Both Newton's law and Einstein's weak-field law 4Gm/(c²b) qualify.

1. **No star is ever hidden.** For every true angular offset β ≥ 0 there is exactly one same-side image, and it passes outside the body (b > R).
2. **There is an empty zone.** Every such image has b² ≥ G M_Earth r_Neptune / c². With real values this is b ≥ about 140 km, around a body whose radius is at most about 18 cm. The bound does not depend on the star, the bending law, the mass or the distance.
3. **Stars behind the body are doubled.** Every star with Dβ ≤ R, which straight-line optics would hide, also has an image on the opposite side. That image lies outside the body, with 2b² ≥ G M_Earth r_Neptune / c² (about 100 km).

For comparison, a five-Earth-mass planet of ordinary size at 500 AU has an Einstein radius of about 2600 km. This is smaller than the planet, so the planet really does block stars. Star-occultation searches can find a planet but must find nothing for this body.

## How it follows from the hypothesis

1. Uniqueness of the shaping body transfers the other properties to any body that shapes. Captured gives a time tc after which D exceeds Neptune's distance.
2. Put κ = 2Gm/c². The black hole condition is R ≤ κ. The mass ceiling and the size of Neptune's orbit give 2κ < D (`main`).
3. At b = R the bending is at least κ/R ≥ 1, so R − Dα(R) ≤ R − D < 0. For large b, b − Dα(b) exceeds Dβ. The intermediate value theorem gives a same-side image (`same_exists`), and monotonicity makes it unique (`same_unique`).
4. Multiplying the lens equation by b gives b² = D b α(b) + Dβb ≥ κD (`same_floor`). Since κD > R², the image is outside the body (`same_out`). The mass floor and D > r_Neptune turn κD into the universal bound.
5. For a star with Dβ ≤ R, the opposite-side function Dα(b) − b is at least D − R > R ≥ Dβ at b = R and is negative far out. The intermediate value theorem gives a second image with b > R (`far_exists`). The same multiplication gives κD ≤ b² + Rb ≤ 2b².

## Why the hypothesis is needed

`needs` does not use an empty world. It uses a Solar System in which one half-to-twenty-Earth-mass body really shapes the orbits, with the same motion as the given witness, and Neptune's distance meets the size condition. Only its radius is that of an ordinary extended body, not a black hole. Under Newton's bending law the sole same-side image of a star directly behind it falls inside the body, so the result fails. Black hole compactness is what makes the result true. Capture beyond Neptune supplies the long lever arm, the mass range supplies the universal floor, and uniqueness makes the result hold for every shaping body.

```lean
/-- A light-bending law: continuous, decreasing with impact parameter, and at least `κ / b`. -/
def Bends (κ : ℝ) (α : ℝ → ℝ) : Prop :=
  ContinuousOn α (Set.Ioi 0) ∧ AntitoneOn α (Set.Ioi 0) ∧ ∀ b : ℝ, 0 < b → κ / b ≤ α b

/-- Thin-lens equation, image at impact parameter `b` on the same side as the star, whose
true angular offset is `β`; the lens is at distance `D`. -/
def SameSide (α : ℝ → ℝ) (D β b : ℝ) : Prop := 0 < b ∧ b - D * α b = D * β

/-- Thin-lens equation, image on the side opposite to the star. -/
def FarSide (α : ℝ → ℝ) (D β b : ℝ) : Prop := 0 < b ∧ D * α b - b = D * β

/-- Some body shapes the distant orbits, and each such body never hides a star: the unique
same-side image is always outside it and outside a universal zone, and every star straight
behind it has a second, opposite image outside it. -/
def Result (w : World) : Prop :=
  (∃ j, Shapes w j) ∧
  ∀ j, Shapes w j →
    80 * (w.S.G * w.S.earthMass) < w.S.c ^ 2 * w.S.neptune →
    ∃ tc : ℝ, w.S.sunBirth < tc ∧ tc ≤ w.S.now ∧
      ∀ t ∈ Set.Icc tc w.S.now, ∀ α : ℝ → ℝ,
        Bends (2 * w.S.G * w.S.mass j / w.S.c ^ 2) α → ∀ β : ℝ, 0 ≤ β →
          (∃! b, SameSide α ‖w.actual.bpos j t‖ β b) ∧
          (∀ b, SameSide α ‖w.actual.bpos j t‖ β b →
            w.S.radius j < b ∧
              w.S.G * w.S.earthMass * w.S.neptune / w.S.c ^ 2 ≤ b ^ 2) ∧
          (‖w.actual.bpos j t‖ * β ≤ w.S.radius j →
            ∃ b, FarSide α ‖w.actual.bpos j t‖ β b ∧ w.S.radius j < b ∧
              w.S.G * w.S.earthMass * w.S.neptune / w.S.c ^ 2 ≤ 2 * b ^ 2)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

I read the search results as abstracts and extracts. I did not go through the full papers.

**MATCH**

The numbered core (items 1–3) follows the Lean closely. That covers the size condition, tc, the unique same-side image with b > R, the b² floor, and the far-side image with the 2b² floor. The numbers also check out: 35 cm, about 140 km, about 100 km, 18 cm and 2600 km. The "Result" section still claims more than `Result` says:

- **Occultation searches.** The text says star-occultation searches "must find nothing for this body". `Result` has no flux, magnification, observer, wave optics or search.
  - `Bends` allows any continuous antitone α ≥ κ/b, however steep. On smooth pieces, the same-side image has magnification (b/Dβ)/(1 − Dα′(b)). Both images can therefore be strongly demagnified.
  - For stars with Dβ > R, only the single same-side image is asserted. So the theorem does not exclude a dimming event. "A geometric image exists outside R" is not "occultation searches find nothing".
- **Ordinary planet.** The statements that "the planet really does block stars" and that searches "can find a planet" appear nowhere in `Result`.
- **Body radius.** The "at most about 18 cm" figure comes from the hypothesis, not from `Result`.

**FROM_WILD**

- **What drives the proof.** Items 1–3 use only four facts: R ≤ κ, κ = 2Gm/c² bounded by the mass range, D > r_Neptune, and α ≥ κ/b. The rest is the intermediate value theorem, monotonicity, and multiplying the lens equation by b.
  - This is the textbook fact that a lens smaller than its Einstein radius does not cover its images.
  - The lensing itself is put in by hand through `Bends`.
- **Compactness is used, but far too strongly.** The no-hiding statement essentially needs only R² < κD, meaning R below roughly 1800 km for five Earth masses at 500 AU. The black-hole bound of centimetres is overkill by about 7 orders of magnitude. Any sufficiently compact non-black-hole body gives the same result, so the result does not single out a black hole.
- **`needs`.** It replaces the body with one large enough to cover the image. That shows some compactness is required, but not that the black hole is.
- **Dynamics are decorative.** Newtonian evolution, `Without`, clustering and counterfactual shaping do no work. `∃ j, Shapes w j` is copied directly from the hypothesis. "Every shaping body" is the same single j, through the uniqueness conjunct.
- **`IsPrimordial`.** It is not used at all in the described derivation.
- **`Captured`.** It is used only for "D > r_Neptune after tc". The unbound-then-bound content is discarded.
- **Overall.** The conjuncts are instantiated into a standard lens inequality. Nothing about a black hole shaping the outer orbits produces the conclusion.

**NOVELTY**

- **Agol, "Occultation and Microlensing"** (https://arxiv.org/abs/astro-ph/0207228). The outer image is occulted on approach only if the lens radius exceeds the Einstein radius. The inner image can become unocculted if the lens is smaller than the Einstein radius. This is the content of items 1 and 3.
- **Schneider, "Measuring the radius and mass of Planet Nine"** (https://arxiv.org/abs/1703.09519). Applies occultation and microlensing of background stars to Planet Nine.
- **"The Possibility of Mirror Planet as Planet Nine in Solar System"** (https://arxiv.org/abs/2210.04147). As reported in the search extract, a dark object and an ordinary planet can look alike in microlensing but differ in occultation probability, so occultations tell them apart. This is the headline discriminator.
- **"Kuiper Belt and Oort Cloud Objects: Microlenses or Stellar Occulters?"** (https://arxiv.org/abs/astro-ph/0209545). Uses the same radius-versus-Einstein-radius criterion for outer Solar System bodies.
- **Related work:** Heyl, diffractive microlensing (https://arxiv.org/abs/0910.3922), finite-lens self-lensing (https://arxiv.org/abs/2410.04550, https://arxiv.org/abs/1603.03500), Scholtz and Unwin (https://arxiv.org/abs/1909.11090), and Siraj and Loeb (https://arxiv.org/abs/2005.12280).

I did not find the exact √(G M_Earth r_Neptune)/c floor (b ≥ about 140 km) written out. It is the Einstein-radius bound with the minimum mass and minimum distance inserted, not a new result.

**Searches run**
1. Planet Nine primordial black hole, lensing, Einstein radius and occultation.
2. Lens radius below Einstein radius, image occultation, 500 AU and Gaia.
3. Planet Nine stellar occultation, black hole, no occultation, double image.
