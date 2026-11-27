# White-hole remnants are almost never reached by a single quantum

- Hypothesis: #38 White-hole remnants are dark matter ([file](../../hypotheses/038-white-hole-remnants-are-dark-matter.md))
- Date: 2026-11-24
- Status: REJECTED by the AI check
- Novelty: see check

## Hypothesis assumed
Precise formulation used:

- A black hole of initial mass M evaporates by Hawking emission and then tunnels into a white hole of mass about the Planck mass m. Its interior is huge, but its exterior is that of a hole of mass m.
- These remnants survive to the present and make up a fraction f > 0 of the dark matter.

No lifetime law is assumed, and f need not be 1. Write x = M/m. The case treated is parents that form and evaporate in the present expanding phase (E1).

## Result
Units: ħ = c = k_B = 1, G = 1/m^2 = l_P^2. Let N be the expected number of ambient quanta (cosmic radiation, neutrinos, diffuse matter) that penetrate to a remnant's horizon region between its birth and today.

**(a)** For a remnant born at cosmic time t_i, with g ≤ 106.75 effective species,

**N ≤ 10.0 (t_P/t_i)^(1/2) + 4 × 10^-29.**

**(b)** Birth cannot precede evaporation, so t_i ≥ t_ev = a t_P x^3 with a ≈ 80, and

**N ≤ 1.12 x^(-3/2) + 4 × 10^-29.**

For M = 1 g, N ≤ 1.2 × 10^-7. For M = 10^6 g, N ≤ 1.2 × 10^-16. The probability that a remnant has ever been reached is at most N.

**(c)** In matter with n constituents per unit volume, the arrival rate is at most 16π l_P^2 n. One expected arrival in the age of the universe needs n ≳ 6 × 10^35 cm^-3. Ordinary stars and planets fall short by many orders of magnitude. Neutron-star interiors do not.

The bound is independent of f and of the remnant lifetime. Remnant-remnant encounters are excluded.

## Why it matters
A classical white hole exposed to infalling matter is subject to the Eardley instability, so ambient radiation might be expected to destroy this dark matter. Here the trigger is absent: all but a fraction x^(-3/2) (up to the constant in (b)) never receive one quantum. For absorbed quanta, the consequences are:

- The hidden interior state is not altered by its environment.
- Information release cannot draw on absorbed environmental energy, so it must be paid for from the remnant's own mass of about m.
- Absorption-driven decay cannot make remnant lifetimes differ between halos, voids and ordinary stars. Long residence in a neutron star is the exception.

Earlier discussions of remnant stability use the long wavelength of ambient quanta. I have not seen this arrival-number bound or its x^(-3/2) scaling stated, but I have not done a literature search.

## Logic
1. **Cross-section.** Outside the horizon region the remnant is a Schwarzschild object of mass m, with horizon area A = 16π l_P^2. For ω ≪ m, the absorption cross-section satisfies σv = A for a minimally coupled scalar and σv = A/8 for spin 1/2. For spins 1 and 2 it vanishes as a power of ω/m. For mass μ the s-wave result is multiplied by ξ/(1 - e^(-ξ)) ≤ 1 + ξ, with ξ ≈ 2πμ/(mv) ≪ 1 for nonrelativistic particles here. I use σv ≤ A for all species. This is generous: the Standard Model has only 4 scalar degrees of freedom.

2. **Arrival number.** The expected count is N ≤ A ∫ n dt, with n the number density of quanta. Dimensions: (length^2)(length^-3)(length) = 1.

3. **Number from energy.** For a thermal bath, n ≤ (ζ(3)/π^2) g T^3 and ρ_r = π^2 g T^4/30, so
n ≤ 0.1218 (30/π^2)^(3/4) g^(1/4) ρ_r^(3/4) = 0.280 g^(1/4) ρ_r^(3/4) ≤ 0.90 ρ_r^(3/4).
Unthermalized Hawking quanta are harder than the bath (T_H ≈ 0.04 m/x against T ≤ 0.022 m x^(-3/2), see step 8), so they are fewer for the same energy density.

4. **Energy from age.** While w ≥ 0, d(1/H)/dt = (3/2)(1 + w) ≥ 3/2. Hence H ≤ 2/(3t), and
ρ_r ≤ ρ_tot = 3H^2 m^2/(8π) ≤ m^2/(6π t^2).
This needs neither entropy conservation nor energy accounting for the evaporation. It therefore holds through black-hole domination and continuous or staggered evaporation.

5. **Integral.**
N_early ≤ A (0.90)(m^2/6π)^(3/4) ∫ from t_i of t^(-3/2) dt = 2A (0.90)(0.1105) m^(3/2) t_i^(-1/2).
With A = 50.27/m^2 and t_P = 1/m, this is 10.0 (t_P/t_i)^(1/2).

6. **Late part.** Dark energy makes the total w negative at late times, so I stop step 5 at 1 + z = 30, where radiation pressure still exceeds dark-energy tension (ratio about 30). Afterward n ≤ 750 × 30^3 ≈ 2 × 10^7 cm^-3 for photons plus neutrinos. With A = 1.31 × 10^-64 cm^2 and t_0 = 4.35 × 10^17 s, A c t_0 = 1.7 × 10^-36 cm^3. The contribution is below 4 × 10^-29. Mean baryon density adds negligibly. This proves (a) under the listed inputs.

7. **Use of the parent mass.** A remnant exists only after its parent evaporates, so t_i ≥ a t_P x^3. Then 10.0/√80 = 1.12, giving (b). For M = 1 g, x = 4.6 × 10^4 and x^(3/2) ≈ 9.8 × 10^6. Markov's inequality gives P(at least one arrival) ≤ N.

8. **Regime check.** Step 4 at t_ev gives T ≤ 0.022 m x^(-3/2), which is 2 × 10^-9 m at 1 g, so ω ≪ m holds for the bath. Only the final few quanta of each evaporation, a fraction of order x^-2, have ω near m. Their capture cross-section is about 27π l_P^2, or 1.7A, so they change nothing.

9. **Matter.** The rate is A c n = 3.9 × 10^-54 cm^3 s^-1 × n. Setting rate × t_0 = 1 gives n ≈ 6 × 10^35 cm^-3. At solar-center nucleon densities near 10^26 cm^-3, N ~ 10^-10 over t_0, even for a remnant held there throughout. At 10^39 constituents cm^-3 the waiting time is at least 2.6 × 10^14 s, about 8 Myr. The spin-1/2 factor 1/8 lengthens it, and parton multiplicity shortens it.

10. **Limits and consistency.** As x → ∞, the early term vanishes and only the late floor remains. For remnant mass μm, A scales as μ^2, and so does N. Heavy remnants would not be protected. Setting f → 0 changes nothing, because each remnant is bounded separately. Dark-matter collisionality bounds are respected: σ/m ~ 10^-64 cm^2/(2 × 10^-5 g) ~ 10^-59 cm^2/g for absorption, far below limits near 1 cm^2/g. Relic-abundance and nucleosynthesis limits on M are separate and may exclude some of the x range. The bound is valid wherever they leave parents allowed.

## Where the hypothesis is used
- Step 1: the object has a Planck-area exterior despite its huge interior. Its target area is independent of M.
- Step 7: the remnant is the endpoint of evaporation of a hole of mass M. This sets the earliest exposure time and yields x^(-3/2). A primordial Planck-mass particle would not obey (b).
- Steps 5 and 6: the remnant persists to today as dark matter, so exposure is integrated to t_0.

## Extra inputs
- **E1 (assumed):** Parents form and evaporate in the present expansion. A remnant from before a bounce is not covered by (a) or (b).
- **E2 (assumed):** The exterior is Schwarzschild down to the horizon region. Spin and charge are neglected.
- **E3 (standard):** Low-frequency absorption by a Schwarzschild hole, including massive particles (Unruh). The count uses barrier penetration; no claim is made about what happens afterward.
- **E4 (standard):** Flat Friedmann equation with nonnegative component densities. **(assumed):** w ≥ 0 from the start of the expanding phase until 1 + z = 30. If t is instead measured from the end of inflation, the bounds hold with t_i so measured, because 1/H at that moment is positive and parents form afterward.
- **E5 (assumed):** Standard Model species, g ≤ 106.75. The early coefficient scales as g^(1/4).
- **E6 (assumed):** Ambient quanta are no more numerous than a thermal bath of the same energy density. Coherent light bosonic fields are excluded.
- **E7 (standard):** Semiclassical evaporation time with a ≈ 80. The coefficient in (b) is 10.0 a^(-1/2).
- **E8 (standard):** Measured t_0, photon density and neutrino density. Markov's inequality.
- **E9 (assumed):** Evaporation products of a remnant's own parent have left its vicinity, and local overdensities around the birth site are neglected.

## Weakest step
Step 1 with E2. A Planck-mass object has order-one quantum-gravity corrections at its horizon, so the classical area is the natural scale and not an exact cross-section. If the true value is α times larger, N scales by α. The conservative species counting leaves a margin of about 8 (in the thermal bath, with Standard Model particles, the spin-weighted count is 12.4 against the 106.75 used). Even α = 10^4 would leave N ≲ 10^-3 at 1 g. An effective cross-section not of Planck size, for example one set by the interior volume, would invalidate the result. E6 is the second limitation: a dense coherent field of ultralight bosons could deliver many more quanta. The conclusion concerns only absorption. It does not show that a remnant is stable against its own quantum decay.

## Check report (separate AI call)
VERDICT: INVALID
NOVELTY: NOT FOUND
NOTES:

**Summary.** The order-of-magnitude argument is sound under its full input list. Three things fail:
- The x^(-3/2) law and the "never receive one quantum" conclusion depend on E9, which contradicts published hot-spot physics. Without E9, (b) fails by orders of magnitude at its own 10^6 g example.
- Two constants in (a) and (b) are rounded the wrong way for upper bounds.
- The interpretive conclusions do not follow from an absorption count.

My arithmetic was by hand. I could not open the hot-spot paper 2210.06238 and used its abstract-level numbers plus formulas from 2311.01869.

**Step-by-step check**

1. **Cross-section: passes under E2.**
 - s-wave transmission 4ωk r_s^2 with σ = πΓ/k^2 gives σv = 4πr_s^2 = A. The spin-1/2 value A/8 is right (Unruh).
 - A remnant moving at speed u does not change N. The rest-frame flux gains γ and proper time loses γ, while ω ≪ m.
 - Neglecting charge (E2) matters. A remnant with charge ±e gets a Coulomb focusing factor of about 2πα/v for slow opposite charges.

2. **Count: passes.** N = A∫n dt is dimensionless.

3. **Number from energy: wrong as written.**
 - 0.12179 × (30/π^2)^(3/4) = 0.28038, and 106.75^(1/4) = 3.2143. The product is 0.9012, so "≤ 0.90" is false.
 - The counting slack (g_n = 95.5; spin-weighted 12.4) would repair it. The submission uses that slack only as a margin, not in the derivation.
 - Decoupled species at different temperatures are covered by Hölder's inequality. Soft cascades are covered only by E6.

4. **Energy from age: passes.** H ≤ 2/(3t) needs w ≥ 0 and 1/H ≥ 0 at t = 0. Then ρ ≤ m^2/(6πt^2).

5. **Integral: method passes, constant fails.** 2 × 50.265 × 0.9012 × 0.11054 = 10.015, which exceeds the stated 10.0.

6. **Late part: passes for the mean background.**
 - 747 × 30^3 = 2.0×10^7 cm^-3, times 1.71×10^-36 cm^3, gives 3.4×10^-29.
 - Late local overdensities are not bounded, and E9 excludes only those at the birth site. By step 9, a remnant held in the Sun has N ~ 10^-10. That exceeds (b) at 10^6 g (1.1×10^-16), so (a) and (b) apply only to remnants in diffuse environments.

7. **Parent mass: "t_i ≥ 80 t_P x^3" is not a safe lower bound.**
 - The published lifetime is 407 (f/15.35)^(-1) (M/10^10 g)^3 s. With t_P x^3 = 5.23×10^-30 s at 1 g, a ≈ 77.8 for f = 15.35.
 - The coefficient is then 10.015/√77.8 = 1.135, above the stated 1.12.
 - Emitting gravitons or spinning parents lower a further. E2 neglects the remnant's spin and says nothing about the parent's.
 - The size of this error is about 1.4%, but the claim is a stated bound.

8. **Regime: the bath temperature passes.** T ≤ 0.022 m x^(-3/2) is correct. Quanta near ω ~ m with σ ≈ 1.7A violate the "σv ≤ A for all" used in step 2. This is negligible at large x, but no lower limit on x is stated.

9. **Matter: numbers pass, inference does not.** The rate is an upper bound, so it cannot show that neutron stars do deliver quanta. That needs a lower bound. "At most 16π l_P^2 n" also conflicts with "parton multiplicity shortens it" unless n counts partons at the relevant scale.

10. **Limits: pass.** x → ∞, f → 0 and the μ^2 scaling are fine. The collisionality check is trivial.

**Main physical failure: E9**

- E9 assumes the parent's products are gone and ignores overdensities at birth. Every remnant in this hypothesis is born at the center of an evaporating hole.
- Evaporating small holes heat their surroundings. The peak core temperature is about 2×10^9 GeV for α = 0.1, independent of initial mass. The plateau radius is about 7×10^8 r_H, evaluated at M_* ≈ 0.8 g for the peak.
- My estimate:
 - Core: T ≈ 1.6×10^-10 m, so T^3 ≈ 4.4×10^-30 m^3. Radius ≈ 5×10^13/m. Duration ≈ t_ev(0.8 g) ≈ 4×10^15/m.
 - Rate = A × 0.1218 × 106.75 × T^3 ≈ 2.9×10^-27 m.
 - Remnant at rest: N ~ 1×10^-11.
 - Remnant leaving at the published recoil speed of about 0.1c: N ~ 1.4×10^-12. Leaving at c: N ~ 1.4×10^-13.
- The submission's own spin-weighted counting lowers these about ninefold. All still exceed the claimed 1.2×10^-16 at 10^6 g, by 10^2 to 10^4.
- The hot-spot term does not fall with x. It overtakes x^(-3/2) above roughly 10^3–10^4 g with the submission's counting, or somewhat higher with spin weighting. So the exposure is not x^(-3/2) there.
- N remains ≪ 1, so a much weaker qualitative claim may survive. The "weakest step" section does not mention E9.

**Overclaims**

- "Never receive one quantum" and "the trigger is absent" do not follow. The count omits backscatter of the parent's last Hawking quanta, for which ω ~ m and the local potential is order one. It also omits non-absorptive perturbations and quantum processes.
- "Hidden interior state is not altered by its environment" does not follow. Only absorption is bounded, not scattering, tidal fields or virtual exchange.
- "Must be paid for from the remnant's own mass" is weaker than it reads, for the same reason.

**Use of the hypothesis and triviality**

- The inputs are a Planck-area Schwarzschild exterior and birth after evaporation. White-hole character, interior volume, f and the lifetime never enter. The bound applies to any Planck-mass evaporation relic.
- The "persists to today" use is not needed, since ending the integral earlier only lowers N.
- The core is n × (Planck area) × t with n from the Friedmann equation. It is a short estimate, though not a restatement.

**Consistency with the source**

Rovelli and Vidotto take τ_WH ~ m_o^4 and a window of about 10^10–10^15 g. The 1 g and 10^6 g showcase parents lie outside it, and at 1 g that lifetime is far too short for survival. The submission assumes no lifetime law, so this is not a contradiction. However, the showcase numbers are not the source's dark matter.

**Extra assumptions beyond the hypothesis**

E1–E9, plus these unlisted ones: no significant late overdensity, uncharged remnants in matter, nonspinning parents for a, and x ≫ 1.

**Searches**

I searched for:
- white-hole remnant stability, Eardley instability and ambient radiation
- Planck relic absorption counts
- PBH hot spots
- remnant recoil
- MacGibbon lifetime
- Barrau et al. relics

None of the results showed this arrival-number bound or the x^(-3/2) scaling. The full texts of 2610.31226 and 1906.09930 were not readable to me or not opened, so this is not an exhaustive negative.

**Closest prior work**

- https://arxiv.org/abs/1805.03872 ,  the hypothesis paper. It argues stability because triggering the instability needs trans-Planckian radiation.
- https://arxiv.org/pdf/1804.04147 ,  Vidotto, same wavelength argument.
- https://arxiv.org/pdf/1906.09930 ,  Planck relics with Planck-scale cross-section. Search snippets say it argues against strong absorption of Planck-energy photons.
- https://arxiv.org/abs/2610.31226 ,  Barrau et al., black/white hole metastable relics (abstract only).
- https://arxiv.org/pdf/2609.22644 ,  absorption timescale versus mass for black-hole dark matter (snippet only). It calls the Planck-mass extrapolation formal.
- https://arxiv.org/pdf/1511.00633 ,  background on the Eardley instability (snippet only).

**Sources used against E9 and the constants**

- https://arxiv.org/pdf/2210.06238 ,  hot spots (abstract only)
- https://arxiv.org/pdf/2311.01869 ,  plateau formulas
- https://arxiv.org/pdf/2407.15926 ,  thermalization follow-up (snippet only)
- https://arxiv.org/abs/2102.06517 ,  recoil up to about 0.1c
- https://ar5iv.labs.arxiv.org/html/2105.01627 ,  recoil and dark matter
- https://arxiv.org/pdf/2002.12778 and https://ar5iv.labs.arxiv.org/html/1402.1437 ,  evaporation lifetime (snippets)
