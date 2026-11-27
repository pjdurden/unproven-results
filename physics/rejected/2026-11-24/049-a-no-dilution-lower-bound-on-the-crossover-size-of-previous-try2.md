# A no-dilution lower bound on the crossover size of previous-aeon light spheres in conformal cyclic cosmology

- Hypothesis: #49 Conformal cyclic cosmology ([file](../../hypotheses/049-conformal-cyclic-cosmology.md))
- Date: 2026-11-24
- Status: REJECTED by the AI check
- Novelty: see check

## Hypothesis assumed
Units: c = ħ = k_B = 1. Hats denote the previous aeon.

**H.** The future conformal boundary of the previous aeon and the big bang of ours are one spacelike surface 𝒳. The conformal geometries of the two aeons agree on 𝒳, and together they form one conformal spacetime through 𝒳.

Nothing else is placed under the hypothesis. Field propagation through 𝒳, flatness and the expansion history are listed in Extra inputs. Penrose's reciprocal relation between the two conformal factors is not used.

## Result
For an event at previous-aeon epoch t̂, define:

- R̂_E: the proper event-horizon radius at t̂.
- T̂: the effective photon temperature at t̂, defined by ρ̂_γ = (π²/15)T̂⁴ for the homogeneous photon background.
- s: the fraction (0 ≤ s ≤ 1) of the comoving photon energy at t̂ that reaches 𝒳.
- T_0, D_0: our CMB temperature today and our proper particle horizon today, computed back to 𝒳.
- N_eff: the effective neutrino number at T = 10 keV, counting all non-photon radiation.

The event's future light cone meets 𝒳 in a sphere of comoving radius δ. Our past light cone, extended to 𝒳, meets it in a sphere of comoving radius η_0. Then

**δ/η_0 ≥ B, where B = (1 − 10⁻⁴) s^{1/4} T̂ R̂_E / [(1 + κN_eff)^{1/4} T_0 D_0] and κ = (7/8)(4/11)^{4/3} ≈ 0.2271.**

**Corollary (geometric).** Suppose the event's comoving position is a point of our sphere on 𝒳. Let η_L, with 0 ≤ η_L < η_0, be any conformal time in our aeon, such as last scattering. Then one of two things holds:

- the event's extended light cone meets the sphere we see at η_L in a circle of angular radius α ≥ 2 arcsin(B/2), as seen by us; or
- the whole sphere we see at η_L lies in the closed causal future of the event.

In the first case B < 2 automatically.

**Illustration.** Let the previous aeon have our flat ΛCDM parameters, let s = 1, and let the event be at the epoch matching our present (T̂ = T_0). Let our aeon have a standard hot big bang history back to 𝒳. Then B ≥ 0.31, and in the first case α ≥ 17.8°. Nothing is claimed about amplitude or detectability.

## Why it matters
A constant rescaling of either scale factor seems able to slide previous-aeon lengths to any size relative to ours. The bound removes the freedom in one direction. Shrinking the sphere at fixed T̂, R̂_E and s compresses the inherited photons until they exceed the radiation content of our aeon.

The corollary turns this into a consistency condition on models obeying the listed inputs. If an event with the stated position has a light-cone circle of angular radius α, then B ≤ 2 sin(α/2).

## Logic
1. **Common coordinates.** Both aeons are spatially flat FLRW with homogeneous slices matching at 𝒳 (input). Each is a scale factor squared times a flat metric: ĝ = â²(−dη² + dx̂²) for η < 0 and g_phys = a²(−dη² + dx²) for η > 0, with 𝒳 at η = 0. By H the metrics induced on 𝒳 are conformal. A conformal map of all of flat R³ onto itself is a similarity (Liouville). A constant rescaling of â and a Euclidean motion then make x̂ = x. One flat metric g covers both sides, and its null cones are the null cones of both aeons.

2. **Two radii.** δ = ∫_{t̂}^{∞} dt/â = R̂_E/â(t̂), and η_0 = D_0/a_0.

3. **Photons through 𝒳.** For a homogeneous photon background, E_γ = (scale factor)⁴ρ_γ is the energy density with respect to g, because T_ab → Ω^{-2}T_ab. Free propagation through 𝒳 on g (input) keeps it constant there. By definition of s, the photons of epoch t̂ carry
 E_inh = s(π²/15)[âT̂]⁴
 into our aeon.

4. **Initial budget.** Let E = a⁴ρ in our aeon, with ρ the total energy density excluding Λ. All remaining contributions at 𝒳⁺, including photons emitted after t̂, are assumed to have a non-negative sum. So E(0⁺) ≥ E_inh.

5. **No net dilution.** Conservation gives dE/da = a³(ρ − 3p). Let a_1 be the scale factor at T = 10 keV, after e± annihilation. With ∫(ρ − 3p)a³da ≥ 0 from 𝒳 to a_1 (input), E(a_1) ≥ E(0⁺). Only total E enters, so thermalisation and annihilation of the inherited photons are allowed.

6. **Evaluation.** At a_1, T = T_0a_0/a_1 and
 E(a_1) = (π²/15)(a_0T_0)⁴(1 + κN_eff)(1 + ε).
 Matter contributes ε ≈ T_eq/T = 0.8 eV/10 keV ≈ 8 × 10⁻⁵. Thermal e± pairs are suppressed by e^{−51} and contribute below 10⁻¹⁸. The fourth root shifts by about 2 × 10⁻⁵, which the factor 1 − 10⁻⁴ in B covers.

7. **Combine.** Steps 3 to 6 give (1 − 10⁻⁴)s^{1/4}âT̂ ≤ (1 + κN_eff)^{1/4}a_0T_0. Hence
 δ/η_0 = (R̂_E/D_0)(a_0/â) ≥ B.

8. **Corollary.** At η_L the event's light cone is a sphere of radius δ + η_L. The sphere we see has radius η_0 − η_L. By assumption the centres are a distance η_0 apart.
 - The sphere we see reaches a greatest distance 2η_0 − η_L from the event's position. If δ ≥ 2(η_0 − η_L), this is at most δ + η_L, so the whole sphere lies in the closed future.
 - If δ < 2(η_0 − η_L), the intersection conditions hold strictly: the sum of the radii is η_0 + δ > η_0, and their difference has magnitude |η_0 − 2η_L − δ| < η_0. The intersection is a circle with
 cos α = [2η_0² − δ² − 2η_L(η_0 + δ)]/[2η_0(η_0 − η_L)].
 - Compare with cos α_𝒳 = 1 − δ²/(2η_0²), the value at η_L = 0. The statement cos α ≤ cos α_𝒳 reduces, on clearing positive denominators, to −2η_Lη_0δ ≤ η_Lδ², which is true. So α ≥ α_𝒳 = 2 arcsin(δ/2η_0).
 - In this case B ≤ δ/η_0 < 2, so step 7 gives α ≥ 2 arcsin(B/2).

9. **Numbers.** For H_0 = 67.4 km/s/Mpc and Ω_m = 0.315, R_E ≈ 16.6 Gly and D_0 ≈ 46.2 Gly, with ratio ≈ 0.359. For N_eff = 3.044, (1.691)^{1/4} ≈ 1.140. So B ≈ 0.315, rounded down to 0.31, and 2 arcsin(0.155) ≈ 17.83°, rounded down to 17.8°.

10. **Checks.**
 - *Dimensions:* TR is dimensionless in these units, so B is.
 - *Rescaling:* a constant rescaling of â or a leaves B unchanged.
 - *Late limit:* R̂_E tends to a constant while T̂ ∝ 1/â → 0, so B → 0, consistent with δ → 0. Very late events, such as final black hole evaporation, are not forced to have large circles.
 - *No surviving photons:* s → 0 gives B → 0.
 - *Existing bounds:* N_eff = 3.5 still gives B ≈ 0.310. The result is geometric, so null searches for rings or Hawking spots do not contradict it.

## Where the hypothesis is used
- Step 1: H makes the two induced geometries on 𝒳 conformal. This is what allows x̂ = x, so that δ and η_0 can be compared. Without H their ratio has no meaning.
- Step 3: H supplies the spacetime through which the photons pass. Without it, no previous-aeon photon need appear in our energy budget, and no bound follows.

Absence of inflation is not used in the inequality or the corollary. It enters only the illustration, through the value of D_0. Inflation after 𝒳 would make D_0 very large and B very small.

## Extra inputs
- Both aeons spatially flat, homogeneous FLRW, with homogeneous slices matching at 𝒳: assumed. Our aeon expands from 𝒳 to 10 keV: assumed.
- Free Maxwell fields cross 𝒳 as ordinary solutions on g: assumed. H alone does not imply this. It is usual in the CCC literature.
- A homogeneous photon background in the previous aeon with surviving fraction s: assumed.
- Non-negative sum of all other contributions to E at 𝒳⁺: assumed.
- Conserved total stress excluding Λ, no exchange with Λ, and ∫(ρ − 3p)a³da ≥ 0 from 𝒳 to 10 keV: assumed. Ideal gases satisfy it. An interacting plasma has a trace anomaly that can have either sign, so this is a genuine assumption.
- At T = 10 keV and later, standard composition with T = T_0a_0/a: standard.
- Event's comoving position on our sphere on 𝒳: assumed, corollary only.
- Our ΛCDM parameters, T_0 and N_eff = 3.044: standard. Copying the parameters to the previous aeon, s = 1, and a standard hot big bang history with no inflation: assumed, illustration only.
- Maxwell conformal invariance, the stress tensor scaling, FLRW conservation, Liouville's theorem, flat null geometry: standard.
- Intersecting-sphere geometry for CCC is prior work, as is the assumption of equal radiation constants in the two aeons (Tod, https://arxiv.org/abs/1107.1421). Here equality is not assumed; an inequality is derived.

## Weakest step
Step 4. CCC needs a mechanism at 𝒳 that gives rise to our hot matter. If that sector carries negative effective energy at 𝒳⁺, or drains the inherited photons there, E(0⁺) ≥ E_inh can fail. Free Maxwell crossing excludes the drain exactly at 𝒳, but positivity of the rest is assumed. Next weakest is the integrated condition in step 5, which is extrapolated to arbitrarily early times where the equation of state is unknown.

## Check report (separate AI call)
VERDICT: INVALID
NOVELTY: NOT FOUND
NOTES:

The inequality and the corollary hold, given the listed inputs. The submission fails the "no error" standard because of wrong numbers in steps 9 and 10. The errors are small and conservative: the final B ≥ 0.31 and α ≥ 17.8° remain true. This is a derivation-level check, done by hand.

**Step-by-step findings**

1. **Common coordinates: correct with the listed inputs.**
   - On flat slices, a conformal map of all of R³ onto itself is a similarity, so Liouville's theorem is applied correctly.
   - Rescaling η and x together absorbs the dilation into â.
   - Flatness, homogeneity and slice alignment do most of the work. They are declared.

2. **Radii: correct.** δ = R̂_E/â and η_0 = D_0/a_0. This needs a finite event horizon (Λ̂ > 0) and a finite D_0.

3. **Photons: correct as an input.**
   - ρ → Ω⁻⁴ρ, so a⁴ρ_γ is the energy density with respect to g.
   - Comparing T̂ with T_0 through the same π²/15 also needs the same ħ in both aeons. This is implied only by "ħ = 1" and is not in Extra inputs.

4. **Initial budget: assumed, not derived.** E(0⁺) ≥ E_inh is mostly input, as the author admits. It also covers interference with later-emitted photons and any matter surviving to 𝒳.

5. **No net dilution: correct.** d(a⁴ρ)/da = 4a³ρ − 3a³(ρ + p) = a³(ρ − 3p).

6. **Evaluation at 10 keV: correct.**
   - ε ≈ 8×10⁻⁵, and its fourth root shifts by 2×10⁻⁵ < 10⁻⁴.
   - The e± pair fraction is about 4(m/T)^{5/2}e^{−51.1}/[(2π)^{3/2}π²/15] ≈ 5×10⁻¹⁹, which is below 10⁻¹⁸.
   - κ = 0.2271 is correct.

7. **Combination: correct.** It gives a_0/â ≥ s^{1/4}T̂(1+ε)^{−1/4}/[(1+κN_eff)^{1/4}T_0], hence δ/η_0 ≥ B.

8. **Corollary: correct.**
   - From (δ+η_L)² = η_0² + (η_0−η_L)² − 2η_0(η_0−η_L)cos α, the stated cos α follows.
   - Cross-multiplying cos α ≤ cos α_𝒳 leaves −2η_Lη_0δ ≤ η_Lδ², which is true.
   - Distances from the event's position to our sphere run from η_L to 2η_0 − η_L. The two-case split, including tangency, is right.

9. **Numbers: ERROR.** With H_0 = 67.4 and Ω_m = 0.315, c/H_0 = 4448 Mpc = 14.507 Gly.
   - R_E = (c/H_0)∫₀¹dx/√(0.685 + 0.315x³).
   - Series: [1 − 0.05748 + 0.01133 − 0.00304 + 0.00094 − 0.00032 + 0.00011 − …]/√0.685 = 0.95152/0.82765 = 1.1497. A 5-point Simpson rule gives 1.1497 as well.
   - So R_E = 16.68 Gly, not "≈ 16.6". Radiation changes the integral only at about the 10⁻⁵ level.
   - I get D_0 ≈ 46.1–46.2 Gly, which agrees with theirs.
   - The ratio is therefore 0.361, not 0.359, and B ≈ 0.317, not 0.315. Neither 16.6 nor 0.359 is a correct rounding. Neither is described as a deliberate lower bound; only the final B is said to be rounded down.
   - The final B ≥ 0.31 and 2 arcsin(0.155) = 17.83° still hold.

10. **Checks: partly wrong or weak.**
    - "N_eff = 3.5 still gives B ≈ 0.310" inherits the error. The correct value is 0.361/1.1575 ≈ 0.312.
    - Testing one N_eff value and saying null ring searches do not conflict is not much of a check against existing bounds.
    - Dimensions check out. The late limit (B → 0) and s → 0 limit are right.
    - The rescaling check is true but automatic, since B contains only physical quantities.

**Use of the hypothesis and triviality**
- H supplies the common conformal manifold. Every dynamical statement (photon crossing, positivity, no dilution) is an extra input.
- "Together they form one conformal spacetime through 𝒳" slightly elaborates the stated hypothesis, but fits Penrose's construction.
- The content is short: the inherited comoving photon density cannot exceed ours. It is an inequality version of a radiation-constant match, so modest rather than vacuous.
- The illustration is not sharp. Assuming a standard history with g_* = 106.75, E(0⁺) ≈ 0.38 E(a_1), so the same argument gives δ/η_0 ≳ 0.40. This is a missed strengthening, not an error.

**Extra assumptions, separate from H**
- Flat homogeneous FLRW in both aeons, with aligned slices and monotonic expansion to 10 keV.
- Free Maxwell crossing on g, and the same ħ in both aeons (the latter implicit).
- A homogeneous photon background with surviving fraction s.
- A non-negative remaining budget at 𝒳⁺.
- Conserved non-Λ stress and an integrated ρ ≥ 3p.
- Standard composition below 10 keV.
- Event position on our sphere (corollary only).
- Copied ΛCDM parameters, s = 1 and no inflation (illustration only).

**Repair:** use R_E ≈ 16.68 Gly, ratio ≈ 0.361, B ≈ 0.317 and N_eff = 3.5 → B ≈ 0.312, and list equal ħ as an input. I found no other error.

**Searches**
I searched CCC circle radius and radiation matching; lower bounds on crossover size with event horizon, CMB temperature and N_eff; Nelson–Wilson-Ewing circle sizes; and a⁴ρ conservation across the crossover with Hawking-point radii. I found no T̂R̂_E/(T_0D_0) lower bound. I read the two closest papers only through tool-generated summaries of their HTML versions, and did not check the full text of the others, so NOT FOUND is limited to these searches.

Closest prior work:
- [Tod, 1107.1421](https://arxiv.org/abs/1107.1421) ([HTML read](https://ar5iv.labs.arxiv.org/html/1107.1421)): assumes similar values of the matter and radiation constants in both aeons. It gets sin θ = (τ_LS + τ_∞ − τ_e)/(τ_0 − τ_LS) and an upper limit near 21° without inflation. This is an equality assumption and an upper limit, not this lower bound.
- [Nelson & Wilson-Ewing, 1104.3688](https://arxiv.org/abs/1104.3688): intersecting-sphere geometry. It notes the one-parameter family of conformal mappings (factor α) and gives a maximum near 15° for its chosen mapping. This is the rescaling freedom the submission constrains.
- [Gurzadyan & Penrose, 1011.3706](https://arxiv.org/abs/1011.3706): concentric circles claim.
- [Hawking points, 1808.01740](https://arxiv.org/abs/1808.01740)
- [Some questions about CCC, 2202.10864](https://arxiv.org/abs/2202.10864)
- [CMB signatures of CCC, 2208.06021](https://arxiv.org/abs/2208.06021)
