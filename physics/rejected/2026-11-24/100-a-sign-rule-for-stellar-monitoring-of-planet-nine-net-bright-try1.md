# A sign rule for stellar monitoring of Planet Nine: net brightening for a black hole, net dimming for a planet

- Hypothesis: #100 Planet Nine is a primordial black hole ([file](../../hypotheses/100-planet-nine-is-a-primordial-black-hole.md))
- Date: 2026-11-24
- Status: REJECTED by the AI check
- Novelty: see check

## Hypothesis assumed

Formulation used: the perturber of outer Solar System orbits is a black hole of mass M (reference value 5 Earth masses) at distance D (reference value 500 AU), with no material surface. Its horizon radius is R_s = 2GM/c^2 = 4.4 cm. The alternative is an ordinary planet of the same M and D. No primordial abundance or dark matter annihilation is assumed.

## Result

Let a body of mass M at distance D << D_star pass in front of individually catalogued background stars whose unlensed positions are uniformly distributed. Let R be its opaque radius and define

theta_E^2 = 4GM/(c^2 D), R_E = theta_E D, rho = R/R_E.

Let A(beta) be the total flux of a star's images divided by its unlensed flux. The solid-angle-integrated flux change is

**Omega_net = integral of (A - 1) d^2beta = pi theta_E^2 (2 - rho^2) = 8 pi G M/(c^2 D) - pi R^2/D^2.**

Consequences:

1. **Sign rule.** A black hole gives Omega_net = +2 pi theta_E^2. An opaque body gives a negative value whenever D < D_crit, where
   D_crit = c^2 R^2/(8GM) = R^2/(4 R_s).
   For 5 Earth masses, even an implausibly compact R = 1 Earth radius gives D_crit of about 1500 AU. Thus an ordinary planet at 500 AU must give net dimming, and a black hole must give net brightening.

2. **Fluence prediction.** For n monitored stars per unit solid angle over time T, the expected excess exposure, with each star weighted by its own unlensed flux, is
   S = n T Omega_net.
   It does not depend on the apparent path or speed of the body. At 5 Earth masses, 500 AU, n = 10^6 per square degree and T = 1 year:
   - black hole: S is about +770 star-seconds
   - planet with R = 2.5 Earth radii: S is about -1.4 x 10^4 star-seconds

3. **Null for diffuse light.** Through a fixed image-plane aperture on a uniform unresolved background, the black hole gives zero change and the planet gives -pi R^2/D^2. The positive signal exists only for tracked stars.

I have not seen this integrated sign rule stated for Planet Nine. That lensing could be used to search for such bodies is not new.

## Why it matters

The test uses the sign of a summed signal. It needs no fit to individual impact parameters and does not depend on the halo annihilation model. Finite stellar size and linear time averaging do not alter the integral. For the black hole, it also measures M/D directly.

## Logic

1. **Scales.** GM = 1.99 x 10^15 m^3 s^-2, D = 7.48 x 10^13 m, and theta_E^2 = 1.19 x 10^-15. Hence theta_E = 3.44 x 10^-8 rad = 7.1 mas, and R_E = 2.6 x 10^6 m. Since R_E is about 0.4 Earth radii, plausible planets are larger than their Einstein rings.

2. **Lens equation.** In units of theta_E, beta = theta - 1/theta. A source at beta > 0 has images at radii
   theta_pm = [sqrt(beta^2 + 4) pm beta]/2,
   with theta_+ theta_- = 1 and theta_+^2 + theta_-^2 = beta^2 + 2.

3. **Magnification as area.** Surface brightness is conserved, so A d^2beta is the visible image area. Integrating A over sources with beta < B therefore gives the visible area of their images. Those images fill the annulus theta_-(B) < theta < theta_+(B).

4. **Black hole.** The capture radius is (3 sqrt(3)/2) R_s, about 0.12 m, or 4 x 10^-8 R_E. It is negligible. Thus
   integral over beta < B of (A - 1) = pi[theta_+^2 - theta_-^2 - B^2] = 2 pi[1 - theta_-(B)^2].
   As B grows, theta_-(B) tends to 1/B, so this tends to 2 pi. Direct check:
   integral from 0 to infinity of [(u^2 + 2)/sqrt(u^2 + 4) - u] du = [(u sqrt(u^2 + 4) - u^2)/2] from 0 to infinity = 1.
   Multiplying by 2 pi agrees.

5. **Opaque body.** Choose B with theta_-(B) < rho < theta_+(B). The visible annulus is rho < theta < theta_+(B), so
   integral over beta < B of (A - 1) = pi[theta_+^2 - rho^2 - B^2] = pi[2 - rho^2 - theta_-(B)^2].
   This tends to pi(2 - rho^2). Restoring theta_E^2 gives the result.

6. **Atmosphere.** Suppose a transparent atmosphere only bends rays and its deflection vanishes outside some radius. Then theta_+(B) is unchanged for large B, and the area argument still applies. Here R is the radius inside which rays do not emerge. Refraction can rearrange light curves, but not their integral.

7. **Sign change.** Omega_net = 0 when R^2 = 2R_E^2 = 4R_s D, which gives D_crit. For R = 6.37 x 10^6 m, D_crit = 4.06 x 10^13/(4 x 0.0443) m = 2.3 x 10^14 m, about 1530 AU.

8. **Fluence.** At each instant, the expected summed relative excess is n Omega_net. Integrating over T gives S, with no velocity dependence. For n = 10^6 per square degree = 0.077 per square arcsecond:
   - Black hole: Omega_net = 3.2 x 10^-4 square arcseconds, so S = 7.7 x 10^2 s.
   - Planet with R = 2.5 Earth radii: rho^2 = 38, so multiplying by (2 - 38)/2 = -18 gives -1.4 x 10^4 s.

9. **Events.** The annual parallax path is about 1650 to 2600 arcseconds, depending on ecliptic latitude. The swept area within theta_E is 2 theta_E times this, or 23 to 37 square arcseconds. This gives about 2 to 3 black hole events per year at the chosen dense-field n, and about 0.02 to 0.03 at n = 10^4 per square degree. A typical duration is 2R_E/(30 km/s), about 170 s, though slower near parallax stationary points.

10. **Dimensions.** GM/(c^2 D) and R^2/D^2 are dimensionless, as required for solid angle. S has units of (stars per solid angle)(solid angle)(time), or star-seconds.

11. **Limits.**
    - As M tends to 0 at fixed R, Omega_net tends to -pi R^2/D^2, the ordinary occultation result.
    - As R tends to 0, it tends to 2 pi theta_E^2, the point-lens result.
    - At finite B, the fractional point-lens correction is theta_-(B)^2, about 1/B^2.

12. **Fixed aperture.** A point-lens image aperture of any radius sees the same uniform surface brightness it would see without the lens, so its change is zero. The +2 in step 5 is the area by which the outer images are displaced through a fixed boundary, since theta_+^2 tends to B^2 + 2. This reconciles the two measurements with flux conservation. On the full sky, compensation is spread over 4 pi and is locally negligible.

13. **Consistency with existing bounds.** The computation uses the same M and D as the gravitational hypothesis, so it adds no orbital perturbation. The predicted events are rare outside dense fields, confined to one unknown moving track, and last minutes. Sparse surveys therefore need not have noticed them. No existing null search is claimed to exclude or support the result.

## Where the hypothesis is used

Step 4 uses the absence of a material surface: the black hole sets rho effectively to zero, changing (2 - rho^2) from negative to +2. Its mass and Solar System distance set R_E, the sign threshold and the fluence. A planet with the same M and D produces the opposite sign.

## Extra inputs

- Weak-field, thin-lens general relativity: standard. R_s/R_E is about 2 x 10^-8.
- Surface-brightness conservation: standard.
- Geometric optics: standard. At 500 nm, R_s/lambda is about 10^5.
- D << D_star: standard.
- M = 5 Earth masses and D = 500 AU: assumed reference values. Formulas are general.
- Planet R of at least 1 Earth radius: assumed conservative lower bound. At 5 Earth masses it already requires mean density near 28 g/cm^3, denser than expected for cold iron at this mass.
- Negligible lensing by any bound halo: assumed. As an illustration, 0.1 M spread over 8 AU has convergence of order 0.1(R_E/8 AU)^2, about 10^-15. A central r^(-9/4) profile reaching mass M near 100 AU puts only about 10^-5 M within R_E, up to projection factors.
- No opaque disk, dust cloud or rings around the black hole: assumed.
- Locally uniform positions of monitored stars, uncorrelated with the body: assumed.
- Images unresolved or their fluxes summed, with complete flux-weighted exposure: assumed.
- Densities 10^4 and 10^6 per square degree: assumed illustrations, not survey measurements.

## Weakest step

The mathematical sign rule is robust under its stated assumptions. The weakest link is observational: S is an ensemble expectation, dominated by few and short events, so a finite campaign has large Poisson and brightness-weighting scatter. The unknown sky track, blending and incomplete cadence can bias the sum. Opaque circum-hole material could also reverse the sign: its effective radius need only exceed sqrt(2) R_E, about 3600 km. Observed net dimming therefore rules out only a sufficiently bare black hole. Conversely, statistically secure net brightening at independently known M and D rules out an opaque planet above the corresponding radius.

## Check report (separate AI call)
VERDICT: INVALID
NOVELTY: KNOWN
NOTES:

I rederived the steps by hand. The lens integral is correct. The sign rule that is the headline result does not follow for an ordinary planet. One entry in Result 2 is also inconsistent with its own definition.

**Fatal error: the planet's own light is omitted (Results 1–3; steps 5, 8 and 12)**

The submission treats the ordinary planet as a dark opaque disk. An ordinary planet reflects sunlight. Darkness is not in the hypothesis and is not listed under Extra inputs. "Blending" is mentioned only as a generic observational risk. The definition of A, a star's image flux only, removes the term formally. The conclusions about what a planet "must give", and about what net brightening "rules out", are claims about the measured signal, and those fail.

1. *Planet magnitude.* Take the submission's own case: R = 2.5 R_earth, D = 500 AU.
   - Dilution of sunlight at the planet: 5 log10(500) = 13.5 mag.
   - R/D = 2.1×10^-7, so −2.5 log10[(R/D)^2] = 33.4 mag.
   - With geometric albedo about 0.4: V ≈ −26.7 + 13.5 + 33.4 + 1.0 ≈ 21.
   - Cross-check: scaling Neptune (V ≈ 7.8 at 30 AU) by R^2/D^4 also gives V ≈ 21.
   - Cross-check: Linder & Mordasini give V ≈ 24.3 near aphelion for 5 M_earth. Taking aphelion as about 1100 AU for their 700 AU orbit, D^-4 scaling to 500 AU gives about 21.

2. *Result 3 has the wrong sign for the planet.*
   - The disk covers πR²/D² ≈ 6×10^-3 arcsec². V ≈ 21 over that area is about 15.5 mag/arcsec².
   - The example background, 0.077 stars/arcsec² at V ~ 20, is about 23 mag/arcsec². A bright unresolved Galactic field is about 20–21.
   - The disk is brighter than the background it hides by a factor of about 60 to 1000. The fixed-aperture change is therefore strongly positive, not −πR²/D².

3. *Results 1 and 2 have the wrong measured sign for faint dense-field stars.*
   - For a photometric aperture of radius about 1", planet light adds to each tracked star whenever the planet is inside the aperture.
   - The contribution to the same normalized sum is S_refl ≈ n T (π arcsec²)(F_p/F_*) ≈ 0.077 × 3.14 × 3.16×10^7 × (F_p/F_*) ≈ 7.6×10^6 (F_p/F_*) star-s.
   - The claimed dimming is −1.4×10^4 star-s. Reflected light wins whenever F_p/F_* > about 1.8×10^-3, meaning stars fainter than V ≈ 14.
   - For V ~ 20 stars, the kind needed to reach 10^6 per square degree, S_refl ≈ +3×10^6, about 200 times larger and opposite in sign.
   - An ordinary planet then gives net brightening. The inference "statistically secure net brightening … rules out an opaque planet" is false as stated.
   - The result would need an explicit dark-planet assumption, or perfect subtraction of the planet's light. If that light is measured, the planet is already identified as a visible object and the sign test adds little.

**Second error: the weighting in Result 2**

S = nTΩ_net follows if each star contributes ΔF_i/F_i, each normalized by its own unlensed flux, as step 8 says ("summed relative excess"). Result 2 says "weighted by its own unlensed flux", and Extra inputs says "flux-weighted exposure". Weighting by flux gives nT⟨F⟩Ω_net, in flux-seconds rather than star-seconds. The text is inconsistent.

**Lesser gap: step 6 (atmosphere)**

- The area identity needs B larger than the largest emergent refractive deflection, which can reach order a degree. The Einstein and planet angles are only 7 and 44 mas.
- Flux refracted near R therefore goes to sources up to about 10^5 planet radii away on the sky, each with negligible A − 1.
- The infinite-B integral can be formally right with R the non-emergence radius. A finite catalogue window instead measures a larger, refraction-defined radius. This is not stated. It affects the planet's magnitude, not its formal sign.

**Steps that check out**

- Step 1: θ_E² = 1.19×10^-15, θ_E = 7.1 mas, R_E = 2.6×10^6 m, R_s = 4.4 cm.
- Steps 2–4: lens equation, image identities, annulus argument, the integral equal to 1, and the negligible capture radius.
- Step 5: π(2 − ρ²), correct for image flux only.
- Step 7: D_crit = R²/(4R_s) ≈ 1530 AU for 1 R_earth. This is formal only, because of the fatal error.
- Step 8 arithmetic: 3.2×10^-4 arcsec², +770 s and −1.4×10^4 s. No velocity dependence is correct.
- Step 9: 1650–2600", 23–37 arcsec², 1.8–2.8 events per year, about 170 s.
- Steps 10–11: dimensions and limits are correct.
- Step 12: the black hole aperture null is correct; the planet half fails.
- Step 13: no conflict with existing bounds found. The planet comparison ignores that the planet is directly detectable.
- Hypothesis use: the no-surface property is used and is not strengthened. No dark matter input is needed.
- Extra assumptions needed but unstated: a dark planet (or exact subtraction of its light), and a catalogue window wider than the refraction angle.

**Novelty**

The central formula is already published. Agol (2003) derives μ = 1 + π(2R_E² − R_L²)/A for a spherical lens of radius R_L in front of a uniform source. Multiplying (μ − 1) by the source solid angle gives πθ_E²(2 − ρ²) exactly, with the same sign change at R_L = √2 R_E. Replacing a uniform source by a uniform population of point stars is the same integral. Time-integrating it is an elementary step. I did not find the Planet Nine black hole versus planet sign application itself, and the search was not exhaustive.

Searched: Agol large-source microlensing with finite lens size; Planet Nine primordial black hole occultation, microlensing and brightening versus dimming; Planet Nine reflected-light magnitudes. I read search summaries and abstracts, not full papers.

Closest prior work and sources:
- Agol, Microlensing of Large Sources (core formula): https://arxiv.org/abs/astro-ph/0303457
- Agol, Occultation and Microlensing: https://arxiv.org/abs/astro-ph/0207228
- Scholtz & Unwin (the hypothesis; links it to the OGLE microlensing excess): https://arxiv.org/abs/1909.11090
- Wang et al., mirror planet as Planet Nine (microlensing and occultation contrast, per the search summary): https://arxiv.org/abs/2210.04147
- Linder & Mordasini (planet magnitudes): https://arxiv.org/abs/1602.07465
- Batygin et al., The Planet Nine Hypothesis (detectability in reflected light): https://arxiv.org/abs/1902.10103
