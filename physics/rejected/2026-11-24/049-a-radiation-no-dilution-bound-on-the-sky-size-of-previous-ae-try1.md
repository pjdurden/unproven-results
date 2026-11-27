# A radiation no-dilution bound on the sky size of previous-aeon light spheres in conformal cyclic cosmology

- Hypothesis: #49 Conformal cyclic cosmology ([file](../../hypotheses/049-conformal-cyclic-cosmology.md))
- Date: 2026-11-24
- Status: REJECTED by the AI check
- Novelty: see check

## Hypothesis assumed
Precise formulation used (units c = ħ = k_B = 1):

- **H1.** The future conformal boundary of the previous aeon (hatted) is the big bang surface 𝒳 of ours. Both physical metrics are conformal to one metric g that is smooth across 𝒳: ĝ = Ω̂²g before 𝒳 and g_phys = Ω²g after it.
- **H2.** Free Maxwell fields, being conformally invariant, propagate through 𝒳 as ordinary solutions on g.
- **H3.** As in standard CCC, our aeon has no inflationary stage. It starts directly from 𝒳.

Penrose's reciprocal relation between Ω and Ω̂ is not used.

## Result
Consider an event at previous-aeon epoch t̂. Define:

- R̂_E(t̂): the proper event-horizon radius at t̂.
- T̂(t̂): the effective temperature of the homogeneous photon background, defined by ρ̂_γ = (π²/15)T̂⁴.
- s: the fraction of the comoving photon energy at t̂ that reaches 𝒳 (0 ≤ s ≤ 1).
- T_0 and D_0: our CMB temperature today and our proper particle horizon today, computed back to 𝒳.
- N_eff: the effective neutrino number describing all non-photon radiation after e± annihilation.

Light from the event meets 𝒳 in a sphere of comoving radius δ. Our extended past light cone meets 𝒳 in a sphere of comoving radius η_0. Then

**δ/η_0 ≥ B, with B = s^{1/4} T̂ R̂_E / [(1 + κN_eff)^{1/4} T_0 D_0], κ = (7/8)(4/11)^{4/3} ≈ 0.2271.**

The inequality omits a relative correction below 10⁻⁴.

**Corollary.** Suppose events of epoch t̂ occur at arbitrary comoving positions. Then their light spheres cut our sphere on 𝒳 in geometric circles whose possible angular radii include every value up to at least arcsin[min(1, B)].

**Illustration.** Suppose the previous aeon has our flat ΛCDM parameters and s = 1. For an event at the epoch corresponding to our present (T̂ = T_0), B ≥ 0.31, and circles up to at least 18° in angular radius are geometrically allowed. No claim is made about their amplitude or detectability.

## Why it matters
The relative scale of the two aeons looks free, because a constant rescaling of either scale factor seems to slide previous-aeon lengths to any size on our sky. The bound removes half of that freedom. Previous-aeon lengths cannot be made arbitrarily small on our sky, because shrinking them compresses the inherited photons beyond our radiation budget.

A CCC model for rings can be checked directly. If it requires every circle from epoch t̂ to have angular radius at most α < 90°, it must satisfy B ≤ sin α.

## Logic
1. **Common coordinates.** Take both aeons as spatially flat FLRW. By H1, with g flat, ĝ = â²(η)(−dη² + dx²) for η < 0 and g_phys = a²(η)(−dη² + dx²) for η > 0, with 𝒳 at η = 0. The same x is used on both sides, so comoving lengths can be compared. Null cones are those of g.

2. **Two radii.** An event at η̂ < 0 has its light cone meet 𝒳 at radius δ = −η̂ = ∫_{t̂}^{∞} dt/â = R̂_E(t̂)/â(t̂). Our past cone meets 𝒳 at η_0 = D_0/a_0.

3. **Photon energy through 𝒳.** The Maxwell stress tensor is trace-free and scales as T_ab → Ω^{-2}T_ab. For a homogeneous free photon background, E_γ = (scale factor)⁴ρ_γ is therefore its energy density with respect to g. It is constant for free propagation and, by H2, continuous through 𝒳. Hence the inherited value is
 E_inh = s (π²/15) [â(t̂)T̂(t̂)]⁴.

4. **Initial budget.** Let E = a⁴ρ in our aeon, with ρ the total energy density excluding Λ. At 𝒳⁺ the remaining contributions are assumed non-negative, so E(0⁺) ≥ E_inh.

5. **Monotonicity.** Conservation, dρ/da = −3(ρ + p)/a, gives dE/da = a³(ρ − 3p). If ρ ≥ 3p, E never decreases. Absorption, thermalisation and particle annihilation of the inherited photons are covered because only total E enters. Thus E_inh ≤ E(a_1) at any later a_1.

6. **Evaluation.** Choose T_1 = 10 keV, after e± annihilation, where T = T_0a_0/a. Then
 E(a_1) = (π²/15)(a_0T_0)⁴(1 + κN_eff)(1 + ε).
 Here ε = ρ_m/ρ_r ≈ T_eq/T_1 ≈ 0.8 eV/10 keV ≈ 10⁻⁴. The thermal e± contribution is suppressed by e^{−51}. The fourth root makes the correction about 2 × 10⁻⁵.

7. **Combine.** Steps 3 to 6 give s^{1/4}âT̂ ≤ (1 + κN_eff)^{1/4}a_0T_0, up to that correction. Therefore
 δ/η_0 = (R̂_E/D_0)(a_0/â) ≥ s^{1/4}T̂R̂_E/[(1 + κN_eff)^{1/4}T_0D_0] = B.

8. **Circles.** Spheres of radii δ and η_0 with centres a distance d apart intersect in a circle of angular radius α seen from our comoving position, where cos α = (η_0² + d² − δ²)/(2η_0d).
 - If δ < η_0, minimising cos α over d gives d² = η_0² − δ², so sin α_max = δ/η_0. At d = η_0 + δ, α = 0, and continuity supplies all values between.
 - If δ ≥ η_0, as d decreases from η_0 + δ to its smallest intersecting value δ − η_0 (or towards 0 when δ = η_0), α grows from 0 to at least 90°, so every value up to 90° occurs.

 With step 7 this gives the corollary.

9. **Numbers.** For H_0 = 67.4 km/s/Mpc and Ω_m = 0.315: R_E ≈ 16.6 Gly and D_0 ≈ 46.2 Gly, with ratio ≈ 0.359. For N_eff = 3.044, (1.691)^{1/4} ≈ 1.140. Hence B ≈ 0.315, rounded down to 0.31, and arcsin 0.31 ≈ 18.06°, rounded down to 18°.

10. **Checks.**
 - *Dimensions:* TR is dimensionless, as are δ/η_0 and B.
 - *Rescaling:* constant rescalings of â or a leave B unchanged.
 - *Late limit:* R̂_E → 1/Ĥ_Λ while T̂ ∝ 1/â → 0, so B → 0, matching δ → 0. Very late black hole evaporation is therefore not forced to have a large previous-aeon light sphere, and the bound does not conflict with small claimed Hawking spots.
 - *No radiation:* T̂ → 0 or s → 0 gives B → 0, as it should.
 - *Existing bounds:* N_eff enters only through a fourth root. Even N_eff = 3.5 gives B ≈ 0.310. The bound concerns geometry, so a null ring search does not contradict it.

## Where the hypothesis is used
- H1 supplies the common comoving coordinates in steps 1, 2 and 7. Without it, δ and η_0 cannot be compared.
- H2 supplies continuity of E_γ in step 3. Without it, the inherited photons need not appear in our energy budget.
- H3 permits ρ ≥ 3p from 𝒳 onward. With N e-folds of inflation, ρ − 3p < 0 does not occur (vacuum energy has ρ − 3p = 4ρ > 0), but E grows by about e^{4N} before reheating. Step 5 then still holds. However, D_0 measured back to 𝒳 also grows enormously, so B becomes negligible and the numerical illustration fails. H3 is thus what makes D_0 the ordinary hot big bang value.

## Extra inputs
- Conformal invariance of Maxwell theory and the stress tensor scaling: standard.
- FLRW energy conservation and flat-space null geometry: standard.
- Spatial flatness and homogeneity of both aeons, with their homogeneous slices matching at 𝒳: assumed.
- A homogeneous photon background in the previous aeon, with surviving energy fraction s from t̂ to 𝒳: assumed. The illustration takes s = 1.
- Non-negative total energy density of all other components at 𝒳⁺: assumed.
- Conserved total matter stress in our aeon with ρ ≥ 3p, excluding Λ, from 𝒳 to 10 keV, and no energy exchange with Λ: assumed. It holds for ideal gases of massless and massive particles.
- Standard hot big bang history in our aeon after 𝒳, with N_eff as defined at 10 keV: assumed. The value 3.044 is the standard prediction.
- ΛCDM parameters and T_0 for our aeon: standard. Copying them to the previous aeon is assumed, for the illustration only.
- Events at arbitrary comoving positions: assumed, for the corollary only.

## Weakest step
Step 4. CCC requires a physical mechanism at 𝒳 that turns massless fields and the conformal factor into our hot radiation. If that mechanism carries negative effective energy at 𝒳⁺, or exchanges energy with the inherited photons so as to lower their conformal energy, the inequality E(0⁺) ≥ E_inh fails. H2 excludes the exchange for free Maxwell fields exactly at 𝒳, but positivity of the other sector is an assumption. The next weakest is the extrapolation of ρ ≥ 3p to arbitrarily early times in step 5.

## Check report (separate AI call)
VERDICT: INVALID
NOVELTY: NOT FOUND
NOTES:
The core inequality δ/η_0 ≥ B survives under its listed assumptions. The submission as a whole does not: it has a false boundary case, a false and self-contradictory account of where H3 is used, and undeclared or mislabelled assumptions.

**Steps that check**
- **Step 1–2:** In the common flat metric, δ = ∫dt/â = R̂_E/â and η_0 = D_0/a_0. This is correct given matching homogeneous slices, which the submission declares.
- **Step 3:** T_ab → Ω^{-2}T_ab gives conserved a⁴ρ. The continuity at 𝒳 is correct given H2 and the definition of s.
- **Step 5:** d(a⁴ρ)/da = 4a³ρ − 3a³(ρ+p) = a³(ρ−3p). Correct.
  - ρ ≥ 3p is a real restriction for an interacting plasma. The trace anomaly has either sign, depending on the running couplings. Ideal gases do not establish it near 𝒳, but it is listed as an assumption.
- **Step 6:** κ = 0.2271, ε ≈ 8×10⁻⁵, (1+ε)^{1/4} − 1 ≈ 2×10⁻⁵ and e^{−51} are all right.
- **Step 7:** The algebra is correct. TR is dimensionless in ħ = c = k_B = 1.
- **Step 9:** R_E/D_0 ≈ 0.359, (1.691)^{1/4} ≈ 1.140, B ≈ 0.315 and arcsin 0.31 ≈ 18.06°. N_eff = 3.5 gives 0.310. All correct.
- **Step 10:** The late limit (B → 0 as δ → 0), T̂ → 0, s → 0, and invariance under rescaling a or â all pass.

**Errors and gaps**
1. **Step 8, case δ = η_0: false statement.** Here cos α = d/(2η_0) with 0 < d ≤ 2η_0, so α < 90° strictly. At d = 0 the spheres coincide and there is no circle.
   - The step nevertheless groups this case under δ ≥ η_0 and concludes that "α grows from 0 to at least 90°, so every value up to 90° occurs."
   - The corollary therefore fails at its endpoint when B = 1 is saturated, since arcsin[min(1,B)] = 90° is not attained.
   - The included value α = 0 is a tangency point, not a circle.
   - This is repairable (use a supremum or a half-open interval), but it is false as written.

2. **"Where the hypothesis is used", H3: false and self-contradictory.** It says H3 "permits ρ ≥ 3p from 𝒳 onward". It then shows that inflation also satisfies ρ ≥ 3p (ρ−3p = 4ρ > 0) and that step 5 still holds.
   - So H3 does not supply step 5. It is also not needed for the general inequality, where D_0 is simply the horizon back to 𝒳.
   - It is used only for the numerical value of D_0, and "standard hot big bang history after 𝒳" already supplies that. The stated logical role is wrong.

3. **The hypothesis is strengthened.** The permitted hypothesis is only the conformal identification of 𝒳 with the previous aeon's future infinity.
   - Three further items are added: a metric smooth across 𝒳 (H1), source-free Maxwell propagation through 𝒳 (H2) and no inflation (H3).
   - They are labelled "Hypothesis assumed" and "precise formulation", not listed under extra inputs. H2 carries the result and does not follow from conformal identification of the geometries.
   - "g flat" is introduced with "By H1", but H1 gives only a smooth g. The flat choice and the identity matching of x rest on the later FLRW assumption.

4. **The model test is not derived as stated.** "If it requires every circle from epoch t̂ to have angular radius at most α < 90°, it must satisfy B ≤ sin α" needs events that realise the maximising distance, d² = η_0² − δ².
   - Actual, sparse events could all give small circles while δ/η_0 is large.
   - The arbitrary-position assumption is listed "for the corollary only" and is not repeated in this test.
   - The test also needs the omitted ~2×10⁻⁵ correction, or a strict statement of it.

5. **𝒳 versus the observed sky.** The text speaks of sizes "on our sky" and of checking ring models directly, but it computes circles on 𝒳, not on the last-scattering surface.
   - Tod's observable relation is sin θ = (τ_LS + τ_∞ − τ_e)/(τ_0 − τ_LS).
   - For null propagation to last scattering this is larger than δ/η_0, so the lower bound on the maximum probably survives. That step is absent, and "can be checked directly" is unsupported.

**Triviality**
The bound is not a restatement of the hypothesis. It is, though, a short consequence of a⁴ρ conservation plus step 5's monotonicity. The circle geometry and the ~20° scale are prior work.

**Search**
I searched for CCC maximum circle radius and aeon matching, radiation or Maxwell continuity at crossover, inherited photon density with angular bounds, and scale-factor matching. I read 1107.1421 and 1104.3688 through automated page summaries. I read 1104.3688 and 2503.24263 at abstract level too; the 2503.24263 full text could not be extracted. The others listed are from search-result summaries only.

I found no published inequality δ/η_0 ≥ s^{1/4}T̂R̂_E/[(1+κN_eff)^{1/4}T_0D_0]. NOT FOUND is therefore limited by this access. Closest prior work:
- Tod, "Penrose's circles in the CMB and a test of inflation": https://arxiv.org/abs/1107.1421. It has the same maximum-circle geometry. It assumes similar parameters and radiation constant in the two aeons, finds maxima of about 15°–21°, and says inflation removes the limit. The submission's 18° illustration is close to this and is not cited.
- Nelson and Wilson-Ewing: https://arxiv.org/abs/1104.3688. They use sin θ = r_p/r_o, find a maximum of about 15°, and note the freedom of a constant factor between aeons.
- Meissner and Penrose: https://arxiv.org/abs/2503.24263. They derive a mass-energy conservation law across crossover and relate it to Hawking-spot temperature. This is the closest in idea to the energy matching.
- Framework for CCC: https://arxiv.org/abs/2212.06914. It uses a trace-free, weight −2 stress tensor and radiation FLRW on both sides.
- Hawking points and searches: https://arxiv.org/abs/1808.01740 ; https://arxiv.org/abs/1909.09672 ; https://arxiv.org/abs/2208.06021
