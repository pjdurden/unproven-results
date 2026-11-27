# Cross-correlation law for stochastic classical gravity: separated spheres get 1/d transverse noise but only 1/d³ longitudinal noise

- Hypothesis: #19 Gravity is classical and random ([file](../../hypotheses/019-gravity-is-classical-and-random.md))
- Date: 2026-11-24
- Status: REJECTED by the AI check
- Novelty: see check

## Hypothesis assumed

Gravity is fundamentally classical and is coupled to quantum matter by irreducibly stochastic dynamics.

I fix one formulation, the Markovian, ultralocal Newtonian limit:

- **Field equation.** The classical potential obeys ∇²Φ = 4πG(⟨m⟩ + ξ), where ⟨m⟩ is the mass density in the state conditioned on the classical history. The noise ξ is a real, zero-mean field with E[ξ(x,t)ξ(y,t')] = N δ³(x−y) δ(t−t').
- **Decoherence.** Matter obeys dρ/dt ⊃ −(κ/2)∫d³x [m(x),[m(x),ρ]].
- **Tradeoff.** Complete positivity requires κN ≥ 1/4. In the present normalization this is the known noise-decoherence tradeoff, with efficient continuous measurement of m saturating it. I use it as an input; it is not the result.

Units: N is in kg² s m⁻³ and κ is in m³ kg⁻² s⁻¹, so κN is dimensionless.

## Result

Let A and B be non-overlapping rigid spherically symmetric bodies with center distance d along unit vector n. Let s² denote the mass-weighted mean square radius of each, and define c = (s_A² + s_B²)/3. For uniform balls, c = (R_A² + R_B²)/5.

The two-sided cross-spectrum of their center-of-mass accelerations, at frequencies ω ≪ c_light/d, is

S_ij^AB = 2πG²N [ (δ_ij − n_i n_j)(1/d − c/d³) + n_i n_j (2c/d³) ].

Consequences:

1. **Amplitude-free ratio.** S_long/S_trans = 2c/(d² − c). It contains neither N, κ, G nor the masses. It tends to 0 for d² ≫ c, so point masses have exactly uncorrelated longitudinal noise. For equal uniform balls in contact (d = 2R) it equals **2/9**.

2. **Differential noise.** The gravitational self-noise of a uniform ball, per axis, is S_self = 8πG²N/(5R). For equal balls in contact, the cross-correlations in these units are 1/8 (longitudinal) and 9/16 (transverse). The gravitational part of the differential-acceleration noise is therefore (7/4)S_self longitudinally and (7/8)S_self transversely, **exactly a factor of 2**.

3. **Floor from a superposition.** Suppose a body of density m is held in a superposition of two non-overlapping locations and its total decoherence rate is observed to be at most Γ. Then

   S_trans^AB ≥ (πG²/2Γ)(∫m² d³x)(1/d − c/d³).

   The left side refers to any two macroscopic spheres, unrelated to the superposed body.

## Why it matters

A detection of excess force noise alone could be blamed on many sources. This law supplies a tensor fingerprint at fixed geometry. A smooth ambient tidal field, or a Φ noise with another spatial kernel, generally gives a different tensor. For example, a Φ-noise covariance proportional to 1/|x−y| (Diósi-Penrose type) gives longitudinal:transverse = −2:1, with opposite signs. The present model gives two positive correlations with ratio 2c/(d² − c).

The correlation also survives in pairs of sensors whose local noises are independent. Optimal sensing axes are perpendicular to the separation, not along it.

## Logic

1. **Noise field.** The stochastic acceleration at x is a(x,t) = −G∫d³z ξ(z,t)(x−z)/|x−z|³. Because ξ is one classical field, the same realization acts on both bodies.

2. **Point covariance.** In Fourier space, Φ_k = −4πGξ_k/k². The coefficient of δ(t−t') in E[a_i(x,t)a_j(y,t')] is
   C_ij(r) = G²N ∫d³k/(2π)³ (4π)² (k_i k_j/k⁴) e^{ik·r}, with r = x−y.
   The integrand scales as k⁰ dk at small k, so there is no infrared divergence, although the Φ covariance itself has one. The regularized transform of 1/k⁴ is −r/(8π) plus an infrared constant that derivatives remove. Hence
   C_ij = 2πG²N ∂_i∂_j r = 2πG²N(δ_ij − n_i n_j)/r.

3. **Finite bodies.** The center-of-mass acceleration is the mass-weighted average of a, so r is replaced by its average over both bodies. A shell of radius b has ⟨|x−y|⟩ = d + b²/(3d) at an exterior point, and 1/d is harmonic there. Averaging over both bodies gives exactly F(d) = d + c/d.

4. **Derivatives.** ∂_i∂_j F = n_i n_j F'' + (δ_ij − n_i n_j)F'/d, with F'' = 2c/d³ and F'/d = 1/d − c/d³. This gives the stated tensor. White noise makes the covariance coefficient equal to the two-sided spectrum.

5. **Self-noise.** By isotropy, S_self = (1/3)2πG²N⟨∇²r⟩ = (4π/3)G²N⟨1/|x−y|⟩. For a uniform ball ⟨1/|x−y|⟩ = 6/(5R), so S_self = 8πG²N/(5R).

6. **Contact values.** With d = 2R and c = 2R²/5, the longitudinal bracket is 2c/d³ = 1/(10R), and the transverse bracket is 1/(2R) − 1/(20R) = 9/(20R). Since S_self = 2πG²N·4/(5R), the fractions are 1/8 and 9/16, and their ratio is 2/9. The differential spectrum is 2(S_self − S_AB), giving 7/4 and 7/8.

7. **Quantum backaction does not contaminate the cross-term.** The κ term also gives momentum diffusion, with force cross-spectrum ħ²κ∫∂_i m_A ∂_j m_B d³x. This vanishes for disjoint bodies. It does add to each body's self-noise, so consequence 2 is stated for the gravitational part only, while the tensor and consequence 1 are unaffected.

8. **Floor.** For branches m_1 and m_2, the κ term gives a decoherence rate (κ/2)∫(m_1−m_2)². For disjoint copies this is κ∫m². Noise in Φ can only add dephasing, so Γ ≥ κ∫m². With κN ≥ 1/4 this yields N ≥ ∫m²/(4Γ). Insert this into step 4. Both F'/d and F'' are positive for non-overlapping bodies, because c ≤ (R_A²+R_B²)/3 < d².

**Dimensions.** G²N/d has units (m⁶ kg⁻² s⁻⁴)(kg² s m⁻³)(m⁻¹) = m² s⁻³ = (m s⁻²)²/Hz, as required.

**Limits.** For d → ∞ all correlations vanish. For c → 0 the point result is recovered. All contact correlation coefficients are below 1, as positivity requires. For N → 0 the noise vanishes, but the tradeoff then forces κ → ∞, so the hypothesis excludes that limit.

**Existing bounds.** These are order-of-magnitude checks.

- *Molecules.* Take M ≈ 4×10⁻²³ kg (about 25 kDa), coherent for several ms, so Γ ≲ 130 s⁻¹. Unsmeared nuclear density ρ ≈ 2.3×10¹⁷ kg/m³ gives ∫m² ≈ Mρ ≈ 10⁻⁵ kg²/m³ and N ≳ 2×10⁻⁸ kg² s m⁻³.
- *Precision masses.* For R ≈ 3 cm this predicts about 10⁻¹³ m s⁻²/√Hz per mass. LISA Pathfinder reached roughly 2×10⁻¹⁵ m s⁻²/√Hz differential. **The strictly unsmeared version is therefore excluded**, by about 10⁴ in power.
- *Surviving window.* Smear the coupling over a length ℓ, replacing m by m_ℓ in the decoherence term and in the field source, and smearing ξ in the source likewise. A Gaussian of width ℓ around carbon nuclei gives ∫m_ℓ² ≈ M m_C/(8π^{3/2}ℓ³). Reducing this to about 5×10⁻¹⁰ kg²/m³ requires ℓ ≳ 3×10⁻¹⁴ m. This is an estimate only, and other experiments may push ℓ higher. In the floor, ∫m² becomes ∫m_ℓ². A Gaussian smearing is equivalent to enlarging each s² by 3ℓ², so for R, d ≫ ℓ the tensor law is unchanged up to O(ℓ²/R²) and exponentially small overlap terms.

## Where the hypothesis is used

- **Classicality** makes Φ a single c-number random field with an ordinary joint probability distribution. Both bodies sample the same realization (step 1).
- **Irreducible stochasticity** enters through κN ≥ 1/4, which forces N > 0 and sets the floor (step 8). Without it, N = 0 is allowed and the cross-spectrum can vanish.
- **Ultralocality**, part of the fixed formulation, determines the 1/k⁴ spectrum and hence the tensor shape.

## Extra inputs

1. Markovian, ultralocal, translation-invariant noise: assumed (model choice).
2. Newtonian, quasi-static regime, with slow bodies and ω ≪ c_light/d: assumed. The noise is taken white across the measured band.
3. Tradeoff κN ≥ 1/4: standard for continuous measurement and linear classical-quantum dynamics. Its numerical factor belongs to this normalization.
4. No correlation between ξ and the quantum backaction force (no phase-rotated readout): assumed. Needed for the cross-spectrum.
5. Rigid, spherical, non-overlapping bodies, displaced little compared with d: assumed. Nuclear clumping changes S_self by a relative amount of order R/(N_nuc r_nuc), which is negligible for centimeter bodies, and does not change the cross-term for spherically averaged densities.
6. Shell averages of r and 1/r, and the Fourier transform of 1/k⁴: standard.
7. Smearing length ℓ, used only for compatibility with existing bounds: assumed.
8. Experimental figures are rounded, recalled values used only for order-of-magnitude checks.

## Weakest step

The ultralocal white spectrum of ξ. The hypothesis requires some noise but does not select its spatial kernel or guarantee whiteness at laboratory frequencies. Another kernel keeps the method but changes the tensor, so a failure of the 2/9 ratio would rule out this formulation and not classical stochastic gravity in general. Secondarily, the existing bounds already force a regulator ℓ whose covariant origin is not derived here. Finally, I have not seen this finite-size tensor law or its contact values stated, but I did not carry out a literature search. The underlying ultralocal kernel and its −|x−y| potential covariance are already known.

## Check report (separate AI call)
VERDICT: INVALID
NOVELTY: KNOWN
NOTES:

**Summary.** The kinematic tensor (steps 1–6) is algebraically correct. The argument fails at the bounds check and at the smeared extension, which the submission needs because it declares the unsmeared model excluded. The core tensor, including the finite-sphere longitudinal term, is also already in the literature.

**Steps that check out**
- **Steps 1–2.** a_k = 4πiGkξ_k/k², and FT[1/k⁴] → −r/8π. So C_ij = 16π²G²N·∂_i∂_j r/(8π) = 2πG²N(δ−nn)/r. Correct, with no IR divergence in the acceleration.
- **Step 3.** ⟨|x−y|⟩ over two bodies = d + (s_A²+s_B²)/(3d). Correct.
- **Step 4.** F'' = 2c/d³ and F'/d = 1/d − c/d³. Correct.
- **Steps 5–6.** S_self = 8πG²N/(5R). The contact fractions 1/8 and 9/16, the ratio 2/9, and the differential values 7/4 and 7/8 are all correct.
- **Tradeoff.** For κ/2 = k and N = 1/(8k), κN = 1/4. Correct for the unsmeared, efficient, unrotated case.
- **Step 8.** Γ ≥ κ∫m² and N ≥ ∫m²/(4Γ) are correct for the unsmeared model with disjoint branches.
- **Other checks.** The dimensions, the d → ∞ and c → 0 limits, and the −2:1 Diósi-Penrose comparison are correct.

**Error 1 (fatal): the bounds check omits the backaction noise that step 7 derives.** Step 7 gives each body a force spectrum ħ²κ∫(∂_i m)². The LISA Pathfinder comparison then uses only the gravitational term. My order-of-magnitude check uses the submission's own numbers (M ≈ 2 kg Au-Pt, nuclei summed incoherently):
- *Unsmeared.* N ≈ 2×10⁻⁸ gives κ = 1/(4N) ≈ 1.4×10⁷. For nuclear density and r ~ 5 fm, ∫(∂m)² ~ Mρ/r² ~ 10⁴⁶ kg² m⁻⁵. So S_a ~ ħ²κ∫(∂m)²/M² ~ 10⁻¹⁶–10⁻¹⁵ (m s⁻²)²/Hz, or about 10⁻⁸ m s⁻²/√Hz per mass. The submission says the model "predicts about 10⁻¹³ m s⁻²/√Hz per mass". That is low by about 10⁵ in amplitude. The exclusion is about 10¹⁴ in power, not 10⁴.
- *Claimed window, ℓ = 3×10⁻¹⁴ m.* Here N ≈ 10⁻¹² and κ = Γ/∫m_ℓ² ≈ 2.6×10¹¹.
  - Per axis, ∫(∂_i m_ℓ)² = M m_nuc/(8π^{3/2}ℓ³)·1/(2ℓ²) ~ 3×10⁴¹ kg² m⁻⁵.
  - S_a ~ 2×10⁻¹⁶ (m s⁻²)²/Hz, against a Pathfinder level of about 4×10⁻³⁰.
  - The window is therefore excluded by about 10¹³–10¹⁴ in power, by the very experiment cited as leaving it open.
- *Changing κ does not help.* At fixed ℓ, backaction scales as κ and gravitational noise as N ≥ 1/(4κ), so their product has a floor. At ℓ = 3×10⁻¹⁴ m that floor is ~10⁻⁴⁶ per mass in (power)², against an allowed ~10⁻⁶⁰. Since the floor scales as ℓ⁻⁵, the minimum is ℓ ~ 10⁻¹¹ m, hundreds of times larger than claimed.
- "Other experiments may push ℓ higher" does not cover this. The same experiment and the submission's own step 7 rule the window out.

**Error 2 (fatal for consequence 3 in the surviving model): the smeared prescription violates complete positivity.** The text replaces m by m_ℓ in the decoherence term and in the source, and also smears ξ.
- In Fourier space, with g = e^{−k²ℓ²/2}, the decoherence kernel is κg², the noise kernel is Ng², and the matter-to-Φ drift amplitude is g.
- The tradeoff is kernel-wise: (κg²)(Ng²) ≥ g²/4, i.e. κN ≥ e^{k²ℓ²}/4 for all k. No finite κN satisfies this.
- Equivalently, deconvolving Φ yields m + ξ, an unsmeared measurement, while the model supplies only smeared decoherence.
- κN ≥ 1/4 was an input for the unsmeared pair and is carried over without rederivation. So "in the floor, ∫m² becomes ∫m_ℓ²" does not follow.
- A consistent version leaves ξ unsmeared (or filters the whole record, giving source m_ℓℓ + ξ_ℓ). The submission does not state it.

**Gap 3: missing low-frequency restriction.** Only ω ≪ c_light/d is imposed. ⟨m⟩ responds to body motion, so backaction on A reaches B through the tidal coupling ~GM/(d³ω²). Because backaction power exceeds the gravitational noise by many orders (Error 1), this contaminates S^AB even when GM/(d³ω²) is small. Step 7's claim that backaction "does not contaminate the cross-term" holds only for the direct force correlator. An explicit lower bound on ω is needed, and none is stated. "Displaced little" does not supply it.

**Hypothesis use.** The classical and stochastic parts are used. The tensor itself comes entirely from the added ultralocal kernel, which the submission admits.

**Novelty**
- **Closest prior work:** Oppenheim & Sajjad, *Stochastic modes in postquantum classical gravity*, https://arxiv.org/html/2605.05375v2
  - Eq. 72 gives ⟨∂_iΦ ∂_jΦ⟩ ∝ (δ_ij − r̂_i r̂_j)/r at leading order, i.e. a purely transverse point tensor with vanishing longitudinal part.
  - Eq. 69 integrates the kernel over the mass distributions. Around Eq. 76, for spheres, the self term is (2/3)⟨1/r⟩ and the cross term is 4R²/(5L₀³). That equals this submission's 2c/d³ with c = 2R²/5.
  - It applies this to LISA Pathfinder differential noise.
  - The remaining transverse component is a one-line consequence, since the trace is fixed at 2/d. I did not see the contact values 2/9, 1/8, 9/16 or the factor of 2 stated; they are elementary evaluations.
- **Related:**
  - Two-mass correlated noise on the axis joining the masses, plus diffusion including the D₀ term: https://arxiv.org/html/2603.26075v2
  - Noise-decoherence tradeoff: https://arxiv.org/pdf/2203.01982 ; https://www.nature.com/articles/s41467-023-43348-2.pdf
  - Newtonian limit: https://arxiv.org/pdf/2307.02557
  - Measurement versus feedback smearing: https://arxiv.org/html/2511.00644v2
  - Tilloy-Diósi: https://arxiv.org/pdf/1706.01856
  - Pathfinder as a test of these models: https://arxiv.org/pdf/2403.08912
- **Searches run:** correlated acceleration noise of two masses in classical or postquantum gravity; LISA Pathfinder bounds on classical-quantum gravity; Tilloy-Diósi smearing and heating; torsion-balance or oscillator cross-correlation tests.
- **Limits of the search:** I read 2605.05375, 2603.26075 and 2511.00644 through an extraction tool covering the first ~100,000 characters of each, so the equation numbers come from that extraction. The other links were seen only as search results.
