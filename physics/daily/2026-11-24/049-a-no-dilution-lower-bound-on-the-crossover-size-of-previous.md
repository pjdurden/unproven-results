# A no-dilution lower bound on the crossover size of previous-aeon light spheres in conformal cyclic cosmology

- Hypothesis: #49 Conformal cyclic cosmology ([file](../../hypotheses/049-conformal-cyclic-cosmology.md))
- Date: 2026-11-24
- Status: NOT LEAN-PROVEN (prose only, AI-checked before Lean was required); not reviewed by a human
- Novelty: no prior work found in one AI web search, which does not prove it is new

## Hypothesis assumed
Units: c = ħ = k_B = 1. Hats denote the previous aeon.

**H.** The future conformal boundary of the previous aeon and the big bang of ours are one spacelike surface 𝒳. The conformal geometries of the two aeons agree on 𝒳, and together they form one conformal spacetime through 𝒳.

This is the precise formulation adopted here. Field propagation through 𝒳, flatness and the expansion history are not part of H and are listed in Extra inputs. Penrose's reciprocal relation between the two conformal factors is not used.

## Result
For an event at previous-aeon epoch t̂, define:

- R̂_E: the proper event-horizon radius at t̂ (finite).
- T̂: the effective photon temperature at t̂, defined by ρ̂_γ = (π²/15)T̂⁴ for the homogeneous photon background.
- s: the fraction (0 ≤ s ≤ 1) of the comoving photon energy at t̂ that reaches 𝒳.
- T_0, D_0: our CMB temperature today and our proper particle horizon today, computed back to 𝒳 (finite).
- N_eff: the effective neutrino number at T = 10 keV, counting all non-photon radiation.

The event's future light cone meets 𝒳 in a sphere of comoving radius δ. Our past light cone, extended to 𝒳, meets it in a sphere of comoving radius η_0. Then, under the Extra inputs,

**δ/η_0 ≥ B, where B = (1 − 10⁻⁴) s^{1/4} T̂ R̂_E / [(1 + κN_eff)^{1/4} T_0 D_0] and κ = (7/8)(4/11)^{4/3} ≈ 0.2271.**

**Corollary (geometric).** Suppose the event's comoving position is a point of our sphere on 𝒳. Let η_L, with 0 ≤ η_L < η_0, be any conformal time in our aeon, such as last scattering. Then one of two things holds:

- the event's extended light cone meets the sphere we see at η_L in a circle of angular radius α ≥ 2 arcsin(B/2), as seen by us; or
- the whole sphere we see at η_L lies in the closed causal future of the event.

In the first case B < 2 automatically.

**Illustration.** Let the previous aeon have our flat ΛCDM parameters, let s = 1, and let the event be at the epoch matching our present (T̂ = T_0). Let our aeon have a standard hot big bang history back to 𝒳, with no inflation. Then B ≥ 0.31, and in the first case α ≥ 17.8°. Nothing is claimed about amplitude or detectability.

## Why it matters
A constant rescaling of either scale factor seems able to slide previous-aeon lengths to any size relative to ours. Under the listed inputs, the bound removes that freedom in one direction. Shrinking the sphere at fixed T̂, R̂_E and s compresses the inherited photons until they exceed the radiation content of our aeon.

The corollary gives a consistency condition on models obeying the inputs. If an event with the stated position has a light-cone circle of angular radius α, then B ≤ 2 sin(α/2).

## Logic
1. **Common coordinates.** Both aeons are spatially flat FLRW with homogeneous slices matching at 𝒳 (input). Each metric is a scale factor squared times a flat metric: ĝ = â²(−dη² + dx̂²) for η < 0 and g_phys = a²(−dη² + dx²) for η > 0, with 𝒳 at η = 0. By H the geometries induced on 𝒳 are conformal. A conformal map of all of R³ onto itself is a similarity (Liouville). A constant rescaling of â, with a matching rescaling of η and x̂, and a Euclidean motion then make x̂ = x. One flat metric g covers both sides, and its null cones are the null cones of both aeons.

2. **Two radii.** δ = ∫_{t̂}^{∞} dt/â = R̂_E/â(t̂), and η_0 = D_0/a_0.

3. **Photons through 𝒳.** For a homogeneous photon background, E_γ = (scale factor)⁴ρ_γ is the energy density with respect to g, because T_ab → Ω^{-2}T_ab. Free propagation through 𝒳 on g (input) keeps it constant there. By definition of s, the photons of epoch t̂ carry
 E_inh = s(π²/15)[â(t̂)T̂]⁴
 into our aeon.

4. **Initial budget.** Let E = a⁴ρ in our aeon, with ρ the total energy density excluding Λ. All remaining contributions at 𝒳⁺, including photons emitted after t̂ and their interference with the earlier ones, are assumed to have a non-negative sum. So E(0⁺) ≥ E_inh.

5. **No net dilution.** Conservation gives dE/da = a³(ρ − 3p). Let a_1 be the scale factor at T = 10 keV, after e± annihilation. With ∫(ρ − 3p)a³da ≥ 0 from 𝒳 to a_1 (input), E(a_1) ≥ E(0⁺). Only total E enters, so thermalisation and annihilation of the inherited photons are allowed.

6. **Evaluation.** At a_1, T = T_0a_0/a_1 and
 E(a_1) = (π²/15)(a_0T_0)⁴(1 + κN_eff)(1 + ε).
 Matter contributes ε ≈ T_eq/T ≈ 0.8 eV/10 keV = 8 × 10⁻⁵. Thermal e± pairs are suppressed by e^{−51} and contribute below 10⁻¹⁸. The fourth root shifts by about 2 × 10⁻⁵, which the factor 1 − 10⁻⁴ in B covers.

7. **Combine.** Steps 3 to 6 give (1 − 10⁻⁴)s^{1/4}â(t̂)T̂ ≤ (1 + κN_eff)^{1/4}a_0T_0. Hence
 δ/η_0 = (R̂_E/D_0)(a_0/â(t̂)) ≥ B.

8. **Corollary.** At η_L the event's light cone is a sphere of radius δ + η_L. The sphere we see has radius η_0 − η_L. By assumption the centres are a distance η_0 apart.
 - The sphere we see reaches a greatest distance 2η_0 − η_L from the event's position. If δ ≥ 2(η_0 − η_L), this is at most δ + η_L, so the whole sphere lies in the closed future.
 - If δ < 2(η_0 − η_L), the intersection conditions hold strictly: the sum of the radii is η_0 + δ > η_0, and their difference has magnitude |η_0 − 2η_L − δ| < η_0. The intersection is a circle with
 cos α = [2η_0² − δ² − 2η_L(η_0 + δ)]/[2η_0(η_0 − η_L)].
 - Compare with cos α_𝒳 = 1 − δ²/(2η_0²), the value at η_L = 0. The statement cos α ≤ cos α_𝒳 reduces, on clearing positive denominators, to −2η_Lη_0δ ≤ η_Lδ², which is true. So α ≥ α_𝒳 = 2 arcsin(δ/2η_0).
 - In this case B ≤ δ/η_0 < 2, so step 7 gives α ≥ 2 arcsin(B/2).

9. **Numbers for the illustration.** Take Ω_m = 0.315, Ω_Λ ≈ 0.685, H_0 = 67.4 km/s/Mpc, T_0 = 2.7255 K, N_eff = 3.044. Lengths are in units of 1/H_0 (about 14.51 Gly).
 - R_E = ∫_0^1 dx/√(Ω_Λ + Ω_m x³) ≈ 1.1497 (about 16.68 Gly). Radiation changes this only at about the 10⁻⁵ level. Rounded down: 1.149.
 - D_0 = ∫_0^1 da/√(Ω_r + Ω_m a + Ω_Λ a⁴). Without radiation it is ≈ 3.240. Radiation, with a_eq ≈ 2.9 × 10⁻⁴, lowers it by about (2/√Ω_m)√a_eq ≈ 0.061, giving ≈ 3.18 (about 46.1 Gly). Rounded up: 3.19.
 - So R_E/D_0 ≥ 0.360. With (1 + κN_eff)^{1/4} = (1.691)^{1/4} ≈ 1.140, this gives B ≥ 0.315, quoted as B ≥ 0.31. Then 2 arcsin(0.155) ≈ 17.83°, rounded down to 17.8°.

10. **Checks.**
 - *Dimensions:* T̂R̂_E and T_0D_0 are dimensionless in these units, so B is.
 - *Equal-radiation limit:* if s = 1 and â(t̂)T̂ = a_0T_0, step 2 gives δ/η_0 = R̂_E T̂/(D_0T_0) exactly. This exceeds B by (1 + κN_eff)^{1/4}/(1 − 10⁻⁴), so the bound is respected.
 - *Late limit:* R̂_E tends to a constant while T̂ ∝ 1/â → 0, so B → 0, consistent with δ → 0. Very late events, such as final black hole evaporation, are not forced to have large circles, so small claimed spots from them do not conflict with the bound.
 - *No surviving photons:* s → 0 gives B → 0.
 - *Radiation bounds:* extra radiation weakens the bound only as a fourth root. For the illustration with N_eff = 3.5, D_0 only decreases, and (1.795)^{1/4} ≈ 1.158 gives B ≥ 0.360/1.158 ≈ 0.311 before the 10⁻⁴ factor, so B ≥ 0.31 still holds. The value 3.5 is a sample showing low sensitivity, not a quoted limit.
 - *Ring searches:* the result is geometric and predicts no amplitude, so null searches for rings do not contradict it.

## Where the hypothesis is used
- Step 1: H makes the two induced geometries on 𝒳 conformal. This is what allows x̂ = x, so that δ and η_0 can be compared. Without H their ratio has no meaning.
- Step 3: H supplies the spacetime through which the photons pass. Without it, no previous-aeon photon need appear in our energy budget, and no bound follows.

Absence of inflation is not used in the inequality or the corollary. It enters only the illustration, through the value of D_0.

## Extra inputs
- Both aeons spatially flat, homogeneous FLRW, with homogeneous slices matching at 𝒳: assumed. Our aeon expands from 𝒳 to 10 keV: assumed.
- Finite event horizon in the previous aeon and finite particle horizon in ours: assumed (the first holds for a positive cosmological constant).
- Equal values of c, ħ and k_B in both aeons, so that T̂ and T_0 are defined with the same radiation constant: assumed.
- Free Maxwell fields cross 𝒳 as ordinary solutions on g: assumed. H alone does not imply this. It is usual in the CCC literature.
- A homogeneous photon background in the previous aeon with surviving fraction s: assumed.
- Non-negative sum of all other contributions to E at 𝒳⁺: assumed.
- Conserved total stress excluding Λ, no exchange with Λ, and ∫(ρ − 3p)a³da ≥ 0 from 𝒳 to 10 keV: assumed. Ideal gases satisfy it. An interacting plasma has a trace anomaly that can have either sign, so this is a genuine assumption.
- At T = 10 keV and later, standard composition with T = T_0a_0/a: standard.
- Event's comoving position on our sphere on 𝒳: assumed, corollary only.
- ΛCDM parameters, T_0 and N_eff = 3.044 as in step 9, with neutrinos treated as massless in D_0: standard, illustration only. Copying the parameters to the previous aeon, s = 1, and a standard hot big bang history with no inflation: assumed, illustration only.
- Maxwell conformal invariance, the stress tensor scaling, FLRW conservation, Liouville's theorem, flat null geometry: standard.
- Prior work: intersecting-sphere geometry for CCC, the one-parameter freedom in matching the aeons (Nelson and Wilson-Ewing, https://arxiv.org/abs/1104.3688), and the assumption of similar radiation constants in the two aeons (Tod, https://arxiv.org/abs/1107.1421). Here equality is not assumed; an inequality is derived.

## Weakest step
Step 4. CCC needs a mechanism at 𝒳 that gives rise to our hot matter. If that sector carries negative effective energy at 𝒳⁺, or drains the inherited photons there, E(0⁺) ≥ E_inh can fail. Free Maxwell crossing excludes the drain exactly at 𝒳, but positivity of the rest is assumed. Next weakest is the integrated condition in step 5, which is extrapolated to arbitrarily early times where the equation of state is unknown. This is a derivation under the listed inputs, not a proof.

## Check report (separate AI call)
VERDICT: VALID
NOVELTY: NOT FOUND
NOTES:

I found no error in the conditional derivation. I re-derived the algebra and recomputed the numbers by hand. "VALID" means the inequality follows from H plus the long list of extra inputs, and those inputs do most of the work. It is a derivation, not a proof.

**Step by step**

1. **Common coordinates: correct.**
   - A conformal bijection of R³ is a similarity (Liouville, n ≥ 3). The scale λ is absorbed by â → λâ with η and x̂ rescaled together, and the rest is a Euclidean motion.
   - R³ topology is implicit in "flat FLRW". With flat quotients the argument lifts to the universal cover.
   - H as stated includes one conformal spacetime through 𝒳. This is a precise reading of the claim, openly declared. The reciprocal hypothesis is not used.

2. **Two radii: correct.** δ = ∫dt/â = R̂_E/â(t̂) and η_0 = D_0/a_0. D_0 is computed to 𝒳, so any inflation enters through D_0.

3. **Photons through 𝒳: correct.** For ĝ = Ω²g, T_ab^(ĝ) = Ω^{-2}T_ab^(g) and ρ_g = Ω⁴ρ_ĝ. A homogeneous field has no net flux divergence, so E is constant under free propagation. Free crossing is an extra input and is listed.

4. **Initial budget: follows by assumption.** This is the main physical weakness, and the submission says so. Cross terms are included in the sum assumed non-negative. Existence of E(0⁺), at least as a limit, is implicit.

5. **No net dilution: correct.** d(a⁴ρ)/da = 4a³ρ − 3a³(ρ+p) = a³(ρ−3p). The integrated sign condition and conservation excluding Λ are listed.

6. **Evaluation: correct.**
   - T_eq ≈ 0.80 eV gives ε ≈ 8×10⁻⁵ and a fourth-root shift of 2×10⁻⁵.
   - Thermal e±: ρ_±/ρ_γ ≈ 7×10³ × e^{−51.1} ≈ 5×10⁻¹⁹, below the stated 10⁻¹⁸.
   - The baryon-associated electrons belong in the matter term, and QED corrections are negligible. The 10⁻⁴ margin is enough.

7. **Combine: correct.** The scale-factor freedom cancels in B.

8. **Corollary: correct.**
   - The law of cosines reproduces the stated cos α.
   - The conditions |η_0−2η_L−δ| < η_0 < η_0+δ hold exactly when δ < 2(η_0−η_L), given δ > 0.
   - cos α ≤ cos α_𝒳 reduces to −2η_Lη_0δ ≤ η_Lδ², which is true.
   - The complementary case, greatest distance 2η_0−η_L ≤ δ+η_L, is exhaustive. α may exceed 90°, which is harmless.

9. **Numbers: correct.**
   - R_E: the series gives an integral of 0.95151, times 1.20824 = 1.1497. Radiation shifts it by about −1.5×10⁻⁵.
   - D_0: Simpson's rule gives 0.90928 × 3.56348 = 3.2402 without radiation. Subtracting 0.0607 gives 3.1795, below 3.19.
   - B = 0.36019/1.14039 × (1−10⁻⁴) = 0.3158. 2 arcsin(0.155) = 17.83°.
   - N_eff = 3.5: 0.3602/1.1575 = 0.311.
   - The illustration's inputs are mutually consistent. A standard hot history has E(0⁺)/E(a_1) ≈ 0.38 for g = 106.75, so E grows as required and the true constraint is stronger.

10. **Checks: correct.** B is dimensionless. The limits s→0, late epoch and equal radiation all behave as stated. Small late-evaporation spots do not conflict with the bound.

**Use of H:** H is needed to compare δ with η_0 and to carry photons across. It is not strengthened silently, because propagation is listed as a separate input.

**Triviality:** The proof is short, and the inequality E(a_1) ≥ E_inh is close to the conjunction of two assumptions. Turning it into a gauge-independent bound on δ/η_0, plus the two-case angular statement, is not a restatement of H. Significance is modest.

**Existing bounds:** There is no conflict with published circle sizes.
- Tod finds a maximum of about 20° (15–21° depending on parameters) for τ_e ≥ τ_0, assuming similar constants in both aeons and no inflation.
- The submission's lower bound at τ_e = τ_0 is 17.8° for η_L ≥ 0. It uses a chord geometry, with the event's position on our 𝒳 sphere, rather than Tod's maximal tangent circle.
- Nelson and Wilson-Ewing's maximum of about 15° uses one member of a one-parameter family of mappings and is also a tangent-circle upper bound, so it is not comparable. For example, they give r_o/r_p = 3.75, so δ/η_0 ≈ 0.27 at their chosen scale and with their own approximations.

**Extra assumptions:** The submission's list is essentially complete. I would add R³ topology, existence of E(0⁺) or its limit, and the approximation that "surviving fraction s" is well defined for scattering photons. All are implicit in inputs already listed.

**Literature search**

I searched for CCC circle radius bounds, radiation matching between aeons, photon inheritance through crossover, and lower bounds from a⁴ρ. The PDF of 1104.3688 was not readable, so I relied on tool-extracted HTML text for it and for 1107.1421. For 1309.7271 and 2212.06914 I saw abstracts and search excerpts only. For 2503.24263 I saw only a search excerpt. I found no published inequality of this form. Closest prior work:

- [Tod, 1107.1421](https://arxiv.org/abs/1107.1421) ([ar5iv text](https://ar5iv.arxiv.org/html/1107.1421)): same light-cone geometry, assumes similar radiation constants, gives an upper limit and no conservation inequality.
- [Nelson and Wilson-Ewing, 1104.3688](https://arxiv.org/html/1104.3688): one-parameter matching freedom and upper limit on radius. The submission's citation is accurate.
- [Newman, 1309.7271](https://arxiv.org/abs/1309.7271): under Penrose's conditions the radiation parameters of the two aeons are forced equal. This equality result is closely related and should be cited.
- [Markwell and Stevens, 2212.06914](https://arxiv.org/abs/2212.06914) ([published version](https://link.springer.com/article/10.1007/s10714-023-03142-3)): other relations between the aeons' density parameters. Should be cited.
- [The Physics of CCC, 2503.24263](https://arxiv.org/html/2503.24263v1): claims an invariant relating energy densities across aeons. Should be cited and compared.
- [1808.01740](https://arxiv.org/abs/1808.01740), [1909.09672](https://arxiv.org/abs/1909.09672), [2208.06021](https://arxiv.org/abs/2208.06021): observational searches, no such bound seen.

## 9pm verification (separate agent)
VERDICT: VALID

NOVELTY: NOT FOUND

NOTES:

This is valid as a conditional derivation under the listed Extra inputs. It does not follow from H alone, and the text says so. All algebra and numbers were redone by hand. No code was run.

**My own route.** The ratio δ/η_0 is (R̂_E/D_0)(a_0/â(t̂)). The only unknown is the relative normalisation â/a. A conserved or non-decreasing quantity shared by both aeons bounds it. Here that quantity is a⁴ρ, with inherited photons ≤ total. This gives exactly the stated inequality.

**Step 1: holds.**
- The induced metrics on homogeneous flat slices are conformal.
- A conformal map of all of R³ onto itself is a similarity.
- The scaling is absorbed in â with a joint rescaling of (η, x̂). This leaves ĝ unchanged, and R̂_E/â(t̂) scales consistently.

**Step 2: holds.** δ = R̂_E/â and η_0 = D_0/a_0.

**Step 3: holds.**
- T_ab → Ω⁻²T_ab gives the energy density with respect to g as (scale factor)⁴ρ. It is conserved for free homogeneous Maxwell radiation.
- Later emission is not counted as a benefit. It goes into "other contributions" in step 4.
- Equal radiation constants and Maxwell crossing are listed inputs. Neither G nor Penrose's reciprocal hypothesis is needed.

**Step 4: holds given the listed positivity input.** This is the main physical assumption.

**Step 5: holds.**
- dE/da = 4a³ρ − 3a³(ρ+p) = a³(ρ − 3p).
- Only the integrated condition is needed. Inflation with ρ > 3p does not spoil it.

**Step 6: holds.**
- κ = 0.2271.
- ε ≈ 0.8 eV/10 keV = 8×10⁻⁵, so the fourth-root shift is 2×10⁻⁵, below 10⁻⁴.
- The e± pair fraction is 4(mT/2π)^{3/2} m e^{−m/T}/[(π²/15)T⁴] ≈ 5×10⁻¹⁹, below 10⁻¹⁸.

**Step 7: holds.** The inequality direction is correct, as is the replacement of (1+ε)^{−1/4} by 1 − 10⁻⁴.

**Step 8: holds.**
- The containment condition 2η_0 − η_L ≤ δ + η_L is equivalent to δ ≥ 2(η_0 − η_L).
- Otherwise the triangle inequalities are strict, including η_L = 0. The lower side, η_0 − 2η_L − δ > −η_0, is equivalent to the case condition. The upper side needs only δ > 0.
- The law of cosines reproduces the quoted cos α.
- Cross-multiplying by positive denominators leaves −2η_Lη_0δ ≤ η_Lδ², which is true.
- δ < 2η_0 makes 2 arcsin(δ/2η_0) defined, and B ≤ δ/η_0 < 2.
- Convention: α is measured from the event's direction and may exceed 90°. It should not be replaced by 180° − α. The text's formula fixes this.

**Step 9: holds.**
- The series for R_E with r = 0.45985 gives 0.95152/√0.685 = 1.1497.
- D_0 without radiation, from the Pfaff-transformed hypergeometric series, is 3.2402. The radiation correction is about −0.061, giving 3.18 ≤ 3.19.
- 1.149/3.19 = 0.3602, and 1.6913^{1/4} = 1.1404, so B ≥ 0.3158.
- 2 arcsin(0.155) = 17.834°.
- For N_eff = 3.5, 1.79485^{1/4} = 1.1575, and 0.360/1.158 = 0.311. This holds.

**Step 10: holds.**
- The dimension, equal-radiation, late-time and s → 0 checks are correct.
- The late limit T̂ ∝ 1/â is for a fading background without further sourcing, which is an inessential simplification.

**Counterexample search.** I tried the following:
- s = 0, η_L = 0, and δ near or above 2(η_0 − η_L).
- Inflation in our aeon.
- Extra early dust-like energy, which only raises E.
- A stiff (kination) phase. It violates ρ ≥ 3p, can break the bound, and is explicitly excluded by the integrated input.
- A negative-energy sector at 𝒳⁺, also explicitly excluded.

No counterexample was found inside the inputs.

**Hypothesis.** H is made precise as a smooth conformal join across 𝒳. Extra physics (Maxwell crossing, flatness, positivity, radiation constants) is listed separately. I see no hidden strengthening.

**Prior work.**
- Tod (ar5iv text read): assumes similar constants A, B in both aeons. He obtains an upper limit of about 21° without inflation, and any radius up to 90° with it. The claim's description is accurate. Tod's is an upper limit for later emission under equal constants. The claim is a lower bound for a given epoch, so the two are not in conflict.
- Nelson and Wilson-Ewing (ar5iv text read): a "one-parameter family of allowed conformal mappings", with a maximum of about 15° for their chosen one. The claim's description is accurate.
- Searches covered lower bounds on circle size, photon or radiation matching across the crossover, rescaling freedom, and dark-radiation constraints. They returned upper limits and Hawking-point analyses, but no inequality of this type. The search was not exhaustive.

Sources:
- [Tod, 1107.1421](https://ar5iv.arxiv.org/html/1107.1421)
- [Nelson and Wilson-Ewing abstract, 1104.3688](https://arxiv.org/abs/1104.3688)
- [Nelson and Wilson-Ewing text](https://ar5iv.labs.arxiv.org/html/1104.3688)

The following came from search results only and were not opened:
- [1808.01740](https://arxiv.org/pdf/1808.01740)
- [1909.09672](https://arxiv.org/pdf/1909.09672)
- [2208.06021](https://arxiv.org/pdf/2208.06021)
- [1302.5162](https://arxiv.org/html/1302.5162.pdf)
- [2202.10864](https://arxiv.org/pdf/2202.10864)
