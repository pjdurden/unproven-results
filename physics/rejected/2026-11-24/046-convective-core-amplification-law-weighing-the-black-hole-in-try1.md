# Convective-core amplification law: weighing the black hole inside a Hawking star

- Hypothesis: #46 Some stars have black holes in their cores ([file](../../hypotheses/046-some-stars-have-black-holes-in-their-cores.md))
- Date: 2026-11-24
- Status: REJECTED by the AI check
- Novelty: see check

## Hypothesis assumed
Precise formulation: some main-sequence stars formed around a primordial black hole (PBH). The hole, of mass M, now sits at the center, has M much less than the stellar mass, and supplies a steady accretion luminosity L_acc to the surrounding gas, with fusion supplying the rest. Writing

L_acc = λ · 4πGMc/κ_c

defines the Eddington ratio λ with respect to the central opacity κ_c. No value of λ is assumed.

## Result
Let P_c and P_rad,c = aT_c⁴/3 be the total and radiation pressures of the central plateau (outside the Bondi radius, but well inside the star's pressure scale height). Let q = ∇_rad,0/∇_ad be the central radiative-to-adiabatic gradient ratio due to fusion alone, in a chemically uniform star that would otherwise have a radiative core (q < 1). To leading order in M/M_star:

1. **Threshold.** The hole produces a convective core outside its Bondi region if and only if

   λ > λ_c = 4∇_ad P_rad,c / P_c.

2. **Core mass.** Above threshold, the gas mass m_c of that core is

   m_c / M = (λ/λ_c − 1) / (1 − q).

   The opacity enters only through the definition of λ and through q. The stellar mass and radius do not appear separately.

3. **Tracking.** If λ and the radiative efficiency η stay constant, m_c grows exponentially at the same rate as M, with

   d ln m_c/dt = 4πGλ(1 − η)/(ηκ_c c).

Illustrative numbers for a uniform zero-age star of 1 solar mass (round values P_c = 1.5 × 10¹⁷ erg cm⁻³, T_c = 1.35 × 10⁷ K, ρ_c = 80 g cm⁻³, κ_c = 1.4 cm² g⁻¹, fusion rate 11 erg g⁻¹ s⁻¹):
- P_c/P_rad,c ≈ 1.8 × 10³, λ_c ≈ 0.9 × 10⁻³, and q ≈ 0.7.
- For λ = 1, m_c ≈ 3.7 × 10³ M.
- A hole of 10⁻⁶ solar masses supplies only about 1 percent of a solar luminosity, yet makes a convective core of about 4 × 10⁻³ solar masses.

## Why it matters
The hole itself is a tiny dynamical perturbation, but its convective core is thousands of times more massive. A seismic measurement of m_c therefore weighs the hole:

M = m_c(1 − q)/(λ/λ_c − 1).

A null result, m_c < m_max in a star with q < 1, gives the upper limit M < m_max(1 − q)/(λ/λ_c − 1). This limit can reach hole masses at which L_acc is a small fraction of L. It is conditional on λ and applies only for λ > λ_c. The threshold identifies a seismically quiet class: holes with λ < λ_c leave no convective core outside their Bondi region.

It is already known that accretion can drive central convection in Hawking stars. I have not seen this closed-form mass ratio and threshold stated, but I have not done an exhaustive literature search.

## Logic
1. **Radiative gradient.** At a point enclosing gas mass m, the total enclosed mass is m + M. Radiative diffusion and hydrostatic balance give

   ∇_rad = κPL(m) / [16πGc P_rad (m + M)].

   Dimensions: κL/(Gc × mass) is dimensionless, as is P/P_rad.

2. **Luminosity.** On the central plateau, with nearly constant specific fusion rate ε_n,

   L(m) = L_acc + ε_n m.

   The first term is where the hole enters as an energy source. The hole also adds M to the enclosed mass.

3. **Define** A = κ_c P_c/(16πGc P_rad,c ∇_ad), with units of mass divided by luminosity. Without a hole, ∇_rad/∇_ad tends to Aε_n at the center, so q = Aε_n.

4. **Instability condition.** The gas is Schwarzschild unstable when

   A L_acc + q m > m + M.

5. **Accretion term.** Substituting L_acc,

   A L_acc = λM P_c/(4∇_ad P_rad,c) = (λ/λ_c)M.

   The opacity in A cancels the opacity in the Eddington luminosity.

6. **Boundary.** The condition becomes

   (λ/λ_c − 1)M > (1 − q)m.

   Since q < 1, the right side increases from zero. If λ ≤ λ_c, no m > 0 satisfies it. If λ > λ_c, exactly the interval 0 < m < m_c does, with m_c as in Result 2.

7. **Time dependence.** Let η be radiated power divided by the rest-mass inflow rate. Then dM/dt = (1 − η)L_acc/(ηc²) = [4πGλ(1 − η)/(ηκ_c c)]M. While the central structure is unchanged, m_c/M is constant, which gives Result 3. The rate has units of 1/time because Gκ⁻¹c⁻¹ does. For η = 0.08, λ = 1 and the values above, the e-folding time is about 1.4 × 10⁸ yr. This greatly exceeds the convective turnover time, and it exceeds the Kelvin-Helmholtz time of about 3 × 10⁷ yr, so a quasi-static structure is justified.

8. **Limiting cases.**
   - M → 0 at fixed λ: m_c → 0, recovering the ordinary radiative core.
   - λ → 0: no convective core, as expected for an inert point mass.
   - ε_n → 0: m_c = (λ/λ_c − 1)M, a core driven by accretion alone.
   - q → 1: m_c formally diverges. The star is then about to develop a convective core without a hole, and the plateau approximation fails.

9. **Validity check.** For M = 10⁻⁶ solar masses and λ = 1:
   - The core radius is (3m_c/4πρ_c)^(1/3) ≈ 2.8 × 10⁹ cm.
   - The Bondi radius is about 5 × 10⁴ cm, so the two scales are well separated.
   - The fractional pressure drop across the core is (2π/3)Gρ_c²r²/P_c ≈ 5 percent.
   - Along an adiabat, the edge value of κP/P_rad rises by roughly 7 percent and the mean fusion rate falls by roughly 7 percent. These partly cancel in q. The remaining correction to m_c is expected to be of order 10 percent, and it grows as m_c^(2/3).
   
   The formula should not be extrapolated to much larger holes at λ = 1.

10. **Consistency with existing bounds.** The example changes the luminosity budget by about 1 percent, so it is not excluded by the gross luminosity of an ordinary star. The result sets no PBH abundance and so conflicts with no microlensing or dark-matter limit. It also does not require a hole in the Sun, in line with the authors' view that the Sun probably has none. The zero-age numbers must not be applied directly to the present Sun, whose core has a composition gradient.

## Where the hypothesis is used
- Step 1 uses a central point mass M inside an otherwise ordinary star.
- Step 2 uses its luminosity L_acc, injected at essentially zero gas mass. If L_acc = 0, step 6 gives no core, so the result disappears without accretion power.
- Step 7 uses the hole's growth by accretion.

Capture at star birth also motivates the uniform-composition initial state.

## Extra inputs
- Hydrostatic equilibrium and radiative diffusion: standard.
- Schwarzschild criterion in chemically uniform gas: standard.
- Definition of the Eddington luminosity: standard.
- Uniform composition across and just outside the core, with no convective overshoot: assumed. m_c is the Schwarzschild core; the mixed core may be larger.
- Central plateau: κ, P, T and ε_n nearly constant over m_c, and the background not yet readjusted by the hole: assumed, checked at the estimated 10 percent level in step 9 for M = 10⁻⁶ solar masses, except for global readjustment, which is expected to be of order L_acc/L.
- Bondi radius far inside the core radius, with L_acc emerging as heat rather than as escaping neutrinos or mechanical outflow: assumed.
- Constant λ and η: assumed, for Result 3 only.
- Round zero-age solar values, including ∇_ad = 0.4: assumed, for illustration only.

## Weakest step
The weakest input is λ. Accretion through a convective, possibly rotating envelope could be far from λ = 1, so m_c measures the product of M and (λ/λ_c − 1), not M alone. The next weakest point is the factor 1/(1 − q), which amplifies errors in central structure when q is close to 1. In evolved stars, a composition gradient can also shrink the core and invalidate the uniform Schwarzschild boundary. Within the stated uniform, central-plateau model, the algebra from step 4 to step 6 is exact.

## Check report (separate AI call)
VERDICT: INVALID
NOVELTY: NOT FOUND
NOTES:

**Summary.** The algebra in steps 3–6 is correct in the limit M → 0, at fixed background P_c and T_c. The submission fails on its finite-mass error control. It assigns the wrong order to the readjustment of the background, and the headline example and the "weighing" claim depend on that. A referee looking only at the M → 0 formula would find no algebraic error.

**Step-by-step**

1. **Radiative gradient: correct.** ∇_rad = 3κLP/(16πacGT⁴ m_enc) with P_rad = aT⁴/3 gives the stated form.

2. **L(m) = L_acc + ε_n m: correct on a frozen plateau.** It neglects the gravothermal term and any change of ε_n caused by the hole.

3. **Steps 3–6: correct on the frozen plateau.**
   - A·L_acc = (λ/λ_c)M, and the boundary is (λ/λ_c − 1)M = (1 − q)m.
   - "If and only if" holds only to leading order. The core must also lie outside the gas mass in the Bondi region, m_B ~ (4π/3)ρr_B³, about 10⁻¹¹ M for M = 10⁻⁶ M_sun. The correction is negligible.

4. **Numbers, recomputed.**

| Quantity | Recomputed value |
|---|---|
| P_rad,c | 8.4 × 10¹³ erg cm⁻³ |
| P_c/P_rad,c | 1.79 × 10³ |
| λ_c | 0.89 × 10⁻³ |
| q | 0.685 (rounded to 0.7) |
| m_c/M at λ = 1 | 3.55 × 10³ (3.7 × 10³ with q = 0.7) |
| L_acc | 0.94% of L_sun |
| Core radius | 2.8 × 10⁹ cm |
| GM/c_s² | 4 × 10⁴ cm |
| Pressure drop across the core | 4.7% |
| Rise in edge κP/P_rad | 7% (Kramers opacity on an adiabat) |
| e-folding time | 1.4 × 10⁸ yr |

   Rounding q already shifts m_c by 5%, through the 1/(1 − q) factor.

5. **Fatal: the readjustment estimate in step 9 and "Extra inputs" is wrong.** The submission says the remaining correction is about 10%, and that global readjustment is of order L_acc/L ≈ 1%.

   The hole steepens the temperature gradient. Relative to the hole-free star:
   - Inside the core, δ∇ = (1 − q)∇_ad ≈ 0.12.
   - Outside the core, δ∇ ≈ (1 − q)∇_ad m_c/m, because A·L_acc/m falls only as 1/m.

   Integrate over d ln P with Δ ln P ≡ D ≈ 0.05 across the core, and pressure deficit ∝ m^(2/3):
   - The core contributes (1 − q)∇_ad D ≈ 0.6%.
   - The exterior contributes (1 − q)∇_ad · (2/3)D · ∫_{m_c}^{∞} (m_c/m)(m/m_c)^(−1/3) dm/m_c = 2(1 − q)∇_ad D ≈ 1.2%.

   The total is δ ln T_c ≈ 3(1 − q)∇_ad D ≈ 1.8%, before the star rebalances its luminosity. My rough estimate is that rebalancing leaves about +1%. This scales as D ∝ m_c^(2/3), that is (L_acc/L)^(2/3), not as L_acc/L.

   Effect on m_c, at roughly fixed central pressure:
   - κ ∝ ρT^(−3.5) ∝ T^(−4.5), ε ∝ ρT⁴ ∝ T³ and P/P_rad ∝ T^(−4), so q ∝ κε/T⁴ ∝ T^(−5.5).
   - A 1–1.8% rise in T_c lowers q by 5.5–10%, so 1 − q grows from 0.30 to about 0.34–0.37.
   - λ/λ_c ∝ T^(−4) also falls by 4–7%.
   - Together these reduce m_c by about 15–25%.

   The sign is opposite to the edge enhancement in step 9. The terms are separate, and step 9 does not include this one. For q nearer 1, the q-shift scales as (1 − q) and is then divided by (1 − q), so its relative effect on m_c is about 16.5∇_ad D and does not shrink. These are my estimates, not a stellar-model calculation. They show the claimed error budget is not established, and that the L_acc/L scaling is wrong.

   *Repair:* state the correction as O(m_c^(2/3)) with a computed coefficient, or define P_c, T_c and q as values in the perturbed star. The latter makes the numerical example, which uses hole-free values, inconsistent.

6. **Result 3: gap.** It needs unchanged central structure over growth times of at least 10⁸ yr. By point 5, m_c/M drifts as M^(2/3), so "the same rate" holds only as M → 0. The uniform-composition requirement on the gas just outside the growing core also weakens as hydrogen burns. At λ = 1 the hole grows e-fold after e-fold, yet at 10⁻⁶ M_sun the formula is already near its stated limit.

7. **Seismic "weighing": overclaimed.** In the required uniform-composition star there is no composition jump at the Schwarzschild edge, and ∇ is continuous there. The submission gives no estimate of a frequency signature for a 4 × 10⁻³ M_sun core. Overshoot, which it admits it ignores, means seismology would measure the mixed core rather than m_c. The inversion M = m_c(1 − q)/(λ/λ_c − 1) and the null-result limit are therefore not established observationally.

8. **Choice of λ.** λ is left free, as the hypothesis allows, and the caveat is disclosed. The quoted L_acc, m_c and e-folding time are conditional on λ = 1.

9. **Use of the hypothesis and limits.** The hypothesis is used and not strengthened. The formal limits M → 0, λ → 0, ε_n → 0 and q → 1 behave as stated. Dimensions check throughout. I found no conflict with existing bounds. The threshold λ_c = 4∇_ad P_rad/P is the standard Schwarzschild criterion written for a point source, so that part is close to a restatement. The (1 − q) core-mass formula is a short but nontrivial corollary.

**Literature search**

I searched for analytic convective-core mass in Hawking stars, a convection threshold in Eddington ratio for a black hole in a star, seismic limits, and Markovic's work. I read the HTML versions of the main papers through an automated extraction. The last part of 2312.06782 and of 2606.02726 was not read, and I did not read Markovic's full text. I found neither the closed-form m_c/M nor the threshold stated for Hawking stars. This is not an exhaustive negative.

Closest prior work:
- Bellinger et al. 2023, Solar evolution models with a central black hole: numerical, with accretion making the core convective and a convective core proposed as a seismic signature. It uses L_E = 4πGMc/κ capped by a Bondi-like convective luminosity. https://arxiv.org/abs/2312.06782
- Caplan, Bellinger and Santarelli, Is there a black hole in the center of the Sun?: same luminosity limits. A search summary reports a 10⁻¹² M_sun seed model whose central convective region reaches 1% of the stellar radius. https://arxiv.org/abs/2312.07647
- Accretion of Primordial Black Holes in Stellar Interiors: a qualitative criterion that strong feedback makes ∇_rad exceed ∇_ad, with mixing-length convection around the Bondi sphere; no core-mass formula found. https://arxiv.org/abs/2606.02726
- Markovic 1995, on a hole growing inside a solar-type star, including convection. https://academic.oup.com/mnras/article/277/1/25/1060489
- Formation of sub-Chandrasekhar black holes and red stragglers via Hawking stars. https://arxiv.org/abs/2406.17052
