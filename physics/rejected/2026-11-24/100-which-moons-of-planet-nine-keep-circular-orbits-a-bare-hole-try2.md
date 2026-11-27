# Which moons of Planet Nine keep circular orbits: a bare hole, a dressed hole and a planet give different radii

- Hypothesis: #100 Planet Nine is a primordial black hole ([file](../../hypotheses/100-planet-nine-is-a-primordial-black-hole.md))
- Date: 2026-11-24
- Status: REJECTED by the AI check
- Novelty: see check

## Hypothesis assumed

Formulation used: the perturber is a black hole of mass M on a heliocentric orbit with semi-major axis D and eccentricity e_9. It has no material body, so its gravity at moon distances is that of a point mass plus, possibly, a dark halo.

- **Bare hole:** halo mass near the moon is below the threshold in Result 2.
- **Dressed hole:** the hole has the primordial halo rho proportional to r^(-9/4), as in the literature version of the hypothesis.

The result is conditional on the hole having moons. It does not predict that moons exist.

Notation:
- m_s is the solar mass and b = D sqrt(1 - e_9^2).
- r_g = GM/c^2, n^2 = GM/a^3 and n_o^2 = G m_s/b^3.
- a, e, i and w are the moon's semi-major axis, eccentricity, inclination to the heliocentric orbit and argument of pericentre.
- h = (1 - e^2) cos^2 i and j = sqrt(1 - e^2).

Reference values: M = 5 Earth masses, b = 500 AU. Then GM = 1.99 x 10^15 m^3 s^-2, r_g = 0.0222 m and n_o^2 = 3.17 x 10^-22 s^-2.

## Result

Define

epsilon = 3 r_g (M/m_s) b^3/a^4 = (a_1/a)^4, with a_1 = 8.0 x 10^8 m.

**1. Bare hole.** An initially near-circular moon is unstable to eccentricity growth exactly when

cos^2 i < 3/5 - 4 epsilon/15.

Only general relativity protects it. All inclinations are stable inside

**a_bare = [(4/3) r_g (M/m_s) b^3]^(1/4) = 6.6 x 10^8 m.**

Outside a_bare, a small moon (radius up to about 100 km) is carried inside its disruption distance r_d if

**cos^2 i < h_d(a) = (3/5) j_d^2 - 8 epsilon j_d/[15(1 + j_d)], with j_d^2 = 1 - (1 - r_d/a)^2.**

For r_d = 6 x 10^7 m this polar gap opens at about 9.4 x 10^8 m. At a = 2 x 10^9 m it covers 79.6 to 100.4 degrees.

**2. Halo threshold.** Let the halo mass inside radius r near the moon be f M (r/a)^p, with f << 1 and 0 < p <= 3. Circular orbits of every inclination are stable if

**p f > (3 + 2 epsilon) n_o^2/n^2.**

At a = 2 x 10^9 m and p = 3/4 this requires only f > 5 x 10^-9.

**3. Dressed hole.** For rho proportional to r^(-9/4), with enclosed halo mass reaching M at radius r_M, circular moons of every inclination are stable out to

**a_halo = [(1/4)(M/m_s) b^3 r_M^(-3/4)]^(4/9) = 3.3 AU for r_M = 100 AU.**

**4. Planet, for comparison.** A planet with quadrupole J_2, radius R and spin axis normal to its heliocentric orbit stabilises circular polar moons inside

a_planet = [J_2 R^2 (M/m_s) b^3/2]^(1/5) = 3.8 x 10^9 m

for J_2 = 10^-3 and R = 2.5 Earth radii, up to a small epsilon correction.

Thus the polar stability radii are ordered

**a_bare (0.0044 AU) << a_planet (0.025 AU) << a_halo (3.3 AU).**

The formulas use known ingredients. I have not seen this comparison stated for Planet Nine.

## Why it matters

A circular, near-polar moon found between 0.025 and 3.3 AU would be long-lived around a dressed hole but not around a bare hole or the reference planet. One between 0.0063 and 0.025 AU would disfavour a bare hole. The test responds to halo fractions of order 10^-8 and does not use dark matter annihilation.

## Logic

1. **Solar term.** Averaging the solar quadrupole over both orbits gives R = (n_o^2 a^2/16) F, where
   F_sun = (2 + 3e^2)(3cos^2 i - 1) + 15 e^2 sin^2 i cos 2w.
   F_sun does not depend on the node, so h is conserved.

2. **Relativity.** The term R_GR = 3(GM)^2/(c^2 a^2 j) gives the standard precession 3GMn/(c^2 a j^2). In F it contributes 16 epsilon/j.

3. **Small e.** With cos^2 i = h(1 + e^2) to this order,
   F = const + e^2[A + B cos 2w], A = 15h - 3 + 8 epsilon, B = 15(1 - h).
   Hence A + B = 12 + 8 epsilon and A - B = 30h - 18 + 8 epsilon. The circular orbit is linearly stable when these have the same sign. Since A + B > 0, instability requires A - B < 0, which is the criterion in Result 1. At h = 0 it is epsilon < 9/4, giving a_bare.

4. **Growth rate.** In the variables e cos w and e sin w, the rate is
   gamma = [n_o^2/(8n)] sqrt[(A + B)(B - A)].
   At a = 2 x 10^9 m and h = 0, n = 5.0 x 10^-7 s^-1 and gamma = 1.2 x 10^-15 s^-1. The e-folding time is 27 Myr, or about 165 e-folds in 4.5 Gyr. At 7.8 x 10^8 m there are still about 38.

5. **Maximum eccentricity.** Turning points in e need sin 2w = 0.
   - At w = 0, F(j) - F(1) = 12(1 - j^2) + 16 epsilon(1/j - 1) > 0. An orbit starting at e near 0 therefore cannot turn there.
   - At w = pi/2, F = 30h/j^2 - 20 - 24h + 18j^2 + 16 epsilon/j. Equating this to its j = 1 value and dividing by (1 - j) gives
     h = g(j) = (3/5) j^2 - 8 epsilon j/[15(1 + j)].

   The function g is convex with g(0) = 0, so for h > 0 there is exactly one positive root. If h < g(j_d), that root lies below j_d, so the pericentre passes inside r_d. For h = 0 the nonzero root is the limit, j(1 + j) = 8 epsilon/9.

6. **Gap numbers.** The polar gap opens when epsilon = 9 j_d(1 + j_d)/8. At 9.4 x 10^8 m, epsilon = 0.535, j_d = 0.352 and the right side is 0.534. At 2 x 10^9 m, epsilon = 0.026, j_d = 0.243 and h_d = 0.033, so |cos i| < 0.18.

7. **Halo.** To order e^2, the time average of (r/a)^q is 1 + q(q + 1)e^2/4 (checks: q = -1 gives 1, q = 1 gives 1 + e^2/2, q = 2 gives 1 + 3e^2/2). The halo potential varies as r^(p-1). Its e-dependent disturbing function is therefore -(GM/a) f p e^2/4, with a finite limit at p = 1. In F this is -4 kappa e^2, where kappa = p f n^2/n_o^2. Hence
   A + B = 12 + 8 epsilon - 4 kappa and A - B = 30h - 18 + 8 epsilon - 4 kappa.
   If kappa > 3 + 2 epsilon, then A + B < 0. Since B >= 0, A - B <= A + B < 0, so every inclination is stable.

8. **Threshold and dressed radius.** At 2 x 10^9 m, n^2/n_o^2 = 7.9 x 10^8, so f > 3.05/(0.75 x 7.9 x 10^8) = 5.2 x 10^-9. For Result 3 put p = 3/4, f = (a/r_M)^(3/4) and n^2/n_o^2 = (M/m_s)(b/a)^3, with epsilon negligible. Then kappa = 3 gives a_halo. In AU: 0.25 x 1.5 x 10^-5 x 1.25 x 10^8/31.6 = 14.8, and 14.8^(4/9) = 3.3. There f = 0.08 and n/n_o = 7. For r < a_halo, kappa scales as a^(-9/4), so the whole interior is stable while the profile holds.

9. **Planet.** An aligned planet adds R_J = (n^2 J_2 R^2/4)(3cos^2 i - 1)/j^3. At h = 0 this adds -6 eta e^2 to F, with eta = J_2 R^2 n^2/(n_o^2 a^2). Then A + B = 12 + 8 epsilon - 6 eta and A - B = -18 + 8 epsilon - 6 eta. Both are negative for eta > 2 + 4 epsilon/3, which gives a_planet when epsilon is small. It is small there: epsilon is about 0.002.

10. **Hole multipoles.** For a spinning hole, J_2 R^2 is replaced by at most r_g^2. Its effect relative to the relativistic term is of order r_g/(3a), about 10^-11. Frame dragging is suppressed by about sqrt(r_g/a), about 10^-5. The hole supplies no useful substitute for planetary oblateness.

11. **Dimensions.** r_g b^3 has units of length^4, R^2 b^3 of length^5 and b^3 r_M^(-3/4) of length^(9/4). Their powers 1/4, 1/5 and 4/9 all give lengths. Epsilon, eta and kappa are dimensionless.

12. **Limits.** As c tends to infinity with no halo, epsilon tends to 0. The instability then starts at cos^2 i = 3/5 (39.2 degrees), the usual Lidov-Kozai value. As n_o tends to 0, every f > 0 is stabilising. As f tends to 0, Result 1 returns.

13. **Consistency with existing bounds.** The Hill radius is about 8.5 AU, outside all three radii. The assumed halo holds about 0.16 M inside it, changing the distant perturbing mass by an amount within the hypothesis's mass uncertainty. No moon of Planet Nine is known, so no current observation conflicts. I claim no new exclusion.

## Where the hypothesis is used

Steps 3 and 10 use the absence of a material body: there is no oblateness, so relativity is the only protection for a bare hole. Steps 7 and 8 use the primordial origin, which supplies the r^(-9/4) halo. An ordinary planet instead uses step 9 and has a different radius. The solar distance and mass of the hole set every number.

## Extra inputs

- Doubly averaged quadrupole secular theory: standard. Octupole terms are of order (a/b) e_9, below 10^-4 in the bare and planet zones.
- First post-Newtonian pericentre precession: standard.
- Test-particle moon, near-circular initially, one moon or weakly interacting moons: assumed.
- M = 5 Earth masses, b = 500 AU: assumed reference values.
- r_d = 6 x 10^7 m, about 1.9 (M/rho)^(1/3) at 1000 kg m^-3: assumed. It is used only in the polar gap.
- Small moon for the gap: assumed. For radius 100 km and Love number 10^-3, the moon's tidal bulge contributes about 0.02 to F at j = 0.24, against a solar change of about 18. Larger moons can stop short of disruption. The stability radii do not depend on this.
- No prompt tidal damping of e before disruption: assumed. Damping could strand a moon on a tighter orbit instead of destroying it.
- Fixed heliocentric plane: assumed. Giant planets turn it by roughly 0.2 rad/Gyr and the Galactic tide by about 0.01 rad/Gyr, slower than growth in the quoted zones.
- Residence time of billions of years: assumed. Younger captures need gamma times age much greater than 1.
- Spherical, smooth halo with p = 3/4 and r_M = 100 AU: assumed illustration. The scaling is a_halo proportional to r_M^(-1/3).
- Planet J_2 = 10^-3, R = 2.5 Earth radii, aligned spin: assumed. A tilted planet has a different stability boundary and is not treated.

## Weakest step

The stability algebra follows from the secular model, but applying Result 3 depends on the halo surviving capture, annihilation and solar stripping. Near 3.3 AU, n/n_o is only about 7, so double averaging is approximate there and a_halo is an estimate. Further in it is accurate, and the threshold in Result 2 can replace the assumed profile. The planet comparison is proved only for aligned spin and polar moons. The observational limit is severe: moons may not exist, and a 100 km moon at 500 AU would be near magnitude 32. Because stable moons at non-polar inclinations are allowed in all three cases, a low-inclination moon would decide nothing.

## Check report (separate AI call)
VERDICT: INVALID

NOVELTY: NOT FOUND

NOTES:

This is a check of a derivation, not a proof. Most of the algebra and numbers reproduce. Three stated claims are false under the submission's own equations. The first is in a headline result.

**Errors**

**E1 (fatal; Result 1 with the definition of "bare hole").** A bare hole is defined as one whose halo mass is "below the threshold in Result 2". Result 1 then says such a hole is unstable *exactly* when cos²i < 3/5 − 4ε/15, and that all inclinations are stable inside a_bare. This does not follow. From the submission's own step 7:
- A+B = 12 + 8ε − 4κ
- A−B = 30h − 18 + 8ε − 4κ

Result 2 is only a *sufficient* condition for stability (κ > 3+2ε). Its failure does not make the halo negligible. For 0 < κ < 3+2ε, A+B is still positive, so the true criterion is

cos²i < 3/5 − 4ε/15 + 2κ/15.

The halo precession is retrograde and cancels the prograde relativistic precession. A sub-threshold halo therefore *destabilises* orbits that relativity would protect. Two counterexamples, both "bare" by definition:
- **Inside a_bare:** a = 6×10^8 m, h = 0, ε = 3.22, threshold κ = 9.44. Take κ = 5, which for p = 3/4 is f ≈ 2.3×10⁻¹⁰.
  - A+B ≈ +17.8 and A−B ≈ −12.2, so the polar orbit is unstable.
  - γ ≈ 1.9×10⁻¹⁶ s⁻¹, about 27 e-folds in 4.5 Gyr.
  - Result 1 says every inclination is stable here.
- **Outside a_bare:** a = 2×10^9 m, ε = 0.026, threshold 3.05. Take κ = 2.9.
  - A−B = 30h − 29.4, so instability holds for cos²i < 0.98.
  - Result 1 gives 0.593.

Consequences:
- a_bare is not the stability radius of the stated class of bare holes.
- h_d, the gap edges and the 79.6–100.4° figure are not valid for that class either.
- "Bare" needs κ << 1, or the two-parameter formula. At κ = 5 the polar stability boundary 8ε = 18+4κ moves to ε = 4.75, about 5.4×10^8 m.

Step 12's remark that Result 1 returns as f → 0 is correct, but Result 1 was claimed for a wider range.

**E2 (failed limiting case, step 12).** "As n_o → 0, every f > 0 is stabilising" is false as a limit of Result 2. ε contains b³ ∝ n_o⁻², with ε n_o² = 3 r_g n²/a. The threshold therefore becomes

p f > 2ε n_o²/n² → 6 r_g/a,

which is finite and not zero. ε was silently held fixed. Without the Sun a circular orbit is trivially stable, but a small halo is not "stabilising": it reduces the relativistic precession. This is the same missed GR–halo cancellation as in E1.

**E3 (Result 3 and step 8).** "Circular moons of every inclination are stable out to a_halo" and "the whole interior is stable" are justified by κ ∝ a^(−9/4). The actual condition is κ > 3+2ε, and ε ∝ a⁻⁴ grows faster inward. The two cross where 3(a_halo/a)^(9/4) ≈ 2(a_1/a)^4, at a ≈ 1.6×10^5 m.
- There is a narrow polar-unstable strip at 2ε − 9/2 < κ < 2ε + 3. Inside it the orbit is protected by relativity, not the halo.
- The strip lies far inside r_d, so no 100 km moon is affected.
- The universal claim and its monotonicity argument are still wrong. A lower cutoff was needed.

**Weaker points (not needed for the verdict)**
- The gap condition is stated for moons up to 100 km but omits the tidal-bulge term. That term was checked only at 2×10^9 m. At fixed pericentre its F contribution scales roughly as a^(−3.5), so it is about 0.3 near 9.4×10^8 m. There the solar and relativistic terms cancel, so the opening radius shifts and the "is carried inside" statement is not exact.
- Prompt tidal damping is assumed away. The existing literature on Planet Nine moons finds short damping times (about 0.6 Myr for its fiducial case). The bare-hole destruction claim depends strongly on this assumption.
- a_halo lies at n/n_o ≈ 7 and 0.39 Hill radii, where double averaging is poor. The submission admits this, yet Result 3 states it without qualification and uses it for the 0.025–3.3 AU test.
- The planet radius is for exactly aligned spin and polar orbits. The observational discriminator is not established for "a planet" in general.

**Step-by-step check**
- **Step 1:** correct.
- **Step 2:** correct. The 16ε/j coefficient and a_1 ≈ 8.04×10^8 m reproduce.
- **Step 3:** correct for κ = 0 only. a_bare ≈ 6.6×10^8 m reproduces.
- **Step 4:** correct. γ = 1.2×10⁻¹⁵ s⁻¹, 27 Myr, about 166 and 38 e-folds.
- **Step 5:** correct for κ = 0. The w = 0 and w = π/2 expressions, g(j) and its convexity all reproduce.
- **Step 6:** arithmetic correct for κ = 0 and no tide.
- **Step 7:** correct as a sufficient condition. Its consequence for sub-threshold halos was ignored (E1).
- **Step 8:** the 5.2×10⁻⁹ and 3.3 AU figures reproduce. The "whole interior" inference is wrong (E3).
- **Step 9:** correct for h = 0. η > 2+4ε/3 and 3.8×10^9 m reproduce.
- **Step 10:** correct in order of magnitude. The spin-quadrupole to GR ratio is r_g/(3a).
- **Step 11:** dimensions correct.
- **Step 12:** the c → ∞ and f → 0 limits are right. The n_o → 0 limit is wrong (E2).
- **Step 13:** Hill radius ≈ 8.5 AU and 0.16 M reproduce. I found no conflict with bounds.
- **Use of hypothesis:** the black hole and its r^(−9/4) halo are used. The halo profile and r_M are declared extras. Moons, their age and their initial circularity are further assumptions, also declared.
- **Triviality:** it applies standard Lidov-Kozai theory with short-range forces. The three-way comparison is not a mere restatement.

**Searches**

Queries covered Planet Nine / primordial black hole moons with Lidov-Kozai, relativity and halo; Planet Nine satellites and tidal heating; Lidov-Kozai quenching by a halo or spike combined with relativity; and J2 / short-range-force limits with Planet Nine. I read search summaries, not full papers. I did not find this three-way comparison of radii. The ingredients are known.

Closest prior work:
- [What if Planet 9 is a Primordial Black Hole?](https://arxiv.org/abs/1909.11090) – the hypothesis and microhalo.
- [Searching for Black Holes in the Outer Solar System with LSST](https://arxiv.org/abs/2005.12280) – accretion-flare test of hole versus planet.
- [What if Planet 9 has satellites?](https://arxiv.org/abs/2301.13471) – closest on moons; capture and tidal heating, even for a dark object. Nothing on Lidov-Kozai appeared in the summary.
- [arXiv:2011.14947](https://arxiv.org/abs/2011.14947) – relativistic precession limiting Lidov-Kozai eccentricity.
- [arXiv:2303.09284](https://arxiv.org/abs/2303.09284) and [arXiv:1801.01308](https://arxiv.org/abs/1801.01308) – extended dark mass precession opposing the Schwarzschild precession, the effect missed in E1.
