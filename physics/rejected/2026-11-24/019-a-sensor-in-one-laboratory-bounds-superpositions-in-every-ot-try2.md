# A sensor in one laboratory bounds superpositions in every other: a kernel-free noise-coherence inequality from virtual probes

- Hypothesis: #19 Gravity is classical and random ([file](../../hypotheses/019-gravity-is-classical-and-random.md))
- Date: 2026-11-24
- Status: REJECTED by the AI check
- Novelty: see check

## Hypothesis assumed

Gravity is fundamentally classical, and it is coupled to quantum matter by irreducibly stochastic dynamics.

The precise formulation, in the Newtonian regime, is:

- **H1 (classical field).** The history h of the potential Φ over [0,T] is an ordinary classical random variable. The joint state is a family of positive operators ρ(h) ≥ 0 on the matter Hilbert space. The matter state is ρ = ∫dh ρ(h).
- **H2 (linear stochastic dynamics).** ρ(h) depends linearly on the initial matter state. For a body in a definite location with mass density m_j, the mean of Φ is the Newtonian potential of m_j. The fluctuation about that mean is Gaussian.
- **H3 (homogeneity).** The fluctuation statistics are stationary in time, the same at every place and in every direction, and independent of the matter configuration.

No spatial kernel, white-noise condition, saturation condition or smearing length is chosen.

## Result

**Setup.** Body B (mass m, radius b) is held for time T in a superposition of two locations separated by Δ along a unit vector n. Both are far from other matter whose position depends on the branch. Let p_1 and p_2 be the branch weights, and let V(T) = |ρ_12(T)|/√(p_1 p_2) be the normalized coherence.

Sphere A (mass M, radius a) is any rigid sphere, in any laboratory, at any time. It need not be near B. Let S̄_A be the two-sided power spectrum of the stochastic gravitational force on A along one axis, averaged over the window of duration T:

S̄_A = T ∫df S_A(f) [sin(πfT)/(πfT)]².

For white noise, S̄_A = S_A.

**Inequality.** Let F_j(s) be the Newtonian force that A would feel along n if its center were at s while B was in branch j. Let δF(s) = F_1(s) − F_2(s). Then

**V(T) ≤ exp[ −T δF(s)²/(8 S̄_A) ] for every s.**

Here s is a hypothetical position, unrelated to where A really is. So if V(T) ≥ e^{−ΓT} is observed,

**S̄_A ≥ (1/8Γ) sup_s δF(s)².**

**Explicit form.** Let D = a + b + h, where h is a surface clearance at which Newton's law is trusted. Placing the virtual A on the axis gives a bound on the acceleration noise S̄_a = S̄_A/M², independent of the mass of A:

- For Δ ≥ 2D, with the virtual A between the branches:
  S̄_a ≥ (G²m²/8Γ) [1/D² + 1/(Δ−D)²]².
- For any Δ, with the virtual A beyond one branch:
  S̄_a ≥ (G²m²/8Γ) [1/D² − 1/(D+Δ)²]².
  For Δ ≪ D this becomes G²m²Δ²/(2ΓD⁶).

## Why it matters

1. **It relates experiments that share nothing.** The usual which-path argument bounds B's coherence by the noise of a detector placed beside B. Here the detector and B can be in different laboratories in different years. A quiet sensor anywhere caps the coherence of all static superpositions, and one long-lived superposition sets a noise floor for all spheres.
2. **It is not tied to a kernel.** Ultralocal, Diósi-Penrose and colored-noise versions satisfying H1 to H3 all obey it. A violation would rule out this whole class.
3. **It needs no short-distance regulator.** Only Newton's law at clearance h or greater enters.
4. **Example.** Take m = 10⁻¹⁴ kg (diamond, b ≈ 0.9 μm), Δ = 250 μm and Γ = 0.1 s⁻¹. Let A be a gold sphere with a = 60 μm, and take h = 60 μm, so D ≈ 121 μm. Then √S̄_a ≥ 1.0×10⁻¹⁶ m s⁻²/√Hz, which is a force noise of about 1.7×10⁻²⁴ N/√Hz. Finding a smaller total noise on such a sphere anywhere, in the band below about 1/T, would contradict this formulation (with input 5 below).

## Logic

1. **Branch blocks.** B is static within each branch, so branch weights are conserved. Let ρ_jk(h) be the branch components of ρ(h). By linearity (H2) and the absence of transitions, ρ_jj(h) = p_j P_j(h). Here P_j is the field-history distribution that would arise if B were definitely in location j. (Any other matter degrees of freedom are traced out, which preserves positivity.)

2. **Positivity.** By H1 the 2×2 matrix ρ_jk(h) is positive for each h, so |ρ_12(h)| ≤ √(p_1 p_2 P_1(h) P_2(h)).

3. **Coarse-graining to a virtual probe.** Choose any s and define the classical functional
   I_s[h] = −∫_0^T dt ∫d³x m_A(x−s) n·∇Φ(x,t).
   This is a number computed from the field history. Because the field is classical, I_s has a definite value whether or not a body sits at s. Summing ρ(h) over histories with fixed I_s preserves positivity, so
   |ρ_12(T)| = |∫dI ρ_12(I)| ≤ √(p_1 p_2) ∫dI √(P_1(I)P_2(I)).
   Any non-gravitational dephasing is already included in ρ_12.

4. **Statistics of the functional.** By H2, under P_j the mean of I_s is F_j(s)T, the time-integrated Newtonian force. By H2 and H3 the fluctuation is Gaussian with the same variance in both branches:
   Var I = ∫df S_A(f) [sin(πfT)/(πf)]² = T S̄_A.

5. **Gaussian overlap.** For two Gaussians with means separated by δ and common variance σ², ∫√(P_1P_2) = exp(−δ²/8σ²). With δ = δF(s)T and σ² = T S̄_A, the exponent is −T δF(s)²/(8S̄_A). Hence the inequality.

6. **Moving the probe.** By H3, S̄_A is the same at s as at A's real location, date and axis. So the spectrum in step 5 is that of the real A. The inequality holds for each s, hence for the supremum.

7. **Explicit values.** Outside spherical bodies the force is GMm/r². Put the virtual A between the branches, at distance D from one and Δ−D from the other (Δ ≥ 2D keeps both clearances at least h). The two forces are opposite, so |δF| = GMm[1/D² + 1/(Δ−D)²]. Beyond one branch the forces are parallel, so |δF| = GMm[1/D² − 1/(D+Δ)²]. Dividing by M gives the result. These are specific choices of s, so they give valid lower bounds whether or not they attain the supremum.

**Dimensions.** δF²/S̄_A has units N²/(N² s) = s⁻¹, matching Γ. Also G²m²/(D⁴Γ) = (m s⁻²)² s = (m s⁻²)²/Hz.

**Limits.**
- As Δ → 0, δF → 0 and there is no constraint.
- As G → 0 the floor vanishes.
- As Δ → ∞ the floor saturates at G²m²/(8ΓD⁴).
- As S̄_A → 0, V → 0: a noiseless classical field allows no superposition with δF ≠ 0.

**Check against explicit models.** Let A and B be equal uniform balls of radius R, at Δ = 4R, D = 2R, h = 0. The bound requires ΓS_a ≥ G²m²/(32R⁴) ≈ 0.031 G²m²/R⁴.
- *Ultralocal model.* The noise density is N and Γ = (1/8N)∫(δm)² = 3m²/(16πNR³). The self-noise is S_a = 8πG²N/(5R). The product is 0.30 G²m²/R⁴.
- *Diósi-Penrose-type kernel.* The decoherence kernel is χ/k² and the noise kernel is k²/(4χ). Then Γ = (χm²/4πR)(6/5 − 1/4) and S_a = πG²/(χR³). The product is 0.2375 G²m²/R⁴.

Both minimal models satisfy the inequality, and χ and N cancel as they must.

**Existing bounds.** Rounded, recalled values.
- *Molecules.* Take m ≈ 4×10⁻²³ kg, Δ ≈ 5×10⁻⁷ m, Γ ≈ 130 s⁻¹ and D = 5 cm. The floor is about 4×10⁻⁷³ (m s⁻²)²/Hz. LISA Pathfinder's total noise is about 4×10⁻³⁰, treating its test mass as a sphere of comparable size. There is no conflict.
- *Converse.* If S̄_a ≤ 4×10⁻³⁰ for a sphere with D ≈ 5 cm, the 10⁻¹⁴ kg, 250 μm superposition must have Γ ≥ 2×10⁻¹⁹ s⁻¹, which is harmless.

So the result is consistent with current data but not yet restrictive. It becomes restrictive only for superpositions like the one in the example.

## Where the hypothesis is used

- **Classicality:** steps 2 and 3. Positivity of ρ(h) for each field history, and the existence of a value for I_s with no body at s, both require Φ to be classical. For a quantized field no such ρ(h) exists, and the inequality does not follow.
- **Stochasticity:** steps 4 and 5. The hypothesis supplies the field noise. The inequality then shows that this noise cannot be zero if coherence is observed, and gives its minimum.
- **Homogeneity (H3):** step 6. Without it only the familiar co-located which-path bound remains.

## Extra inputs

1. Newtonian, quasi-static regime, T much longer than the light-crossing time of D and Δ: assumed.
2. Gaussian fluctuations with branch-independent variance: assumed (part of H2, H3).
3. Stationary, homogeneous, isotropic noise, independent of the matter present: assumed (H3). Only the windowed spectrum S̄_A is compared, so whiteness and Markovianity are not needed.
4. B static in each branch, no branch-changing transitions, no loss or postselection, and no other matter responding appreciably to the branch: assumed.
5. Only the field-noise part of A's force noise appears in the inequality. To replace it by the total measured noise, assume that the other contributions, including quantum backaction, are uncorrelated with it. The total is then at least S̄_A. Assumed.
6. Rigid spherical bodies, and Newton's inverse-square law at surface separations of at least h: shell theorem standard, range assumed.
7. Cauchy-Schwarz positivity of 2×2 blocks and the Gaussian overlap integral: standard.
8. The quadratic noise-decoherence tradeoff is used only in the model check, not in the derivation: standard.

## Weakest step

Step 6. Homogeneity is natural for a fundamental law, but some stochastic-gravity models let the noise depend on the local matter density. In that case noise at the empty virtual location need not equal noise at A's real location, and the bound between laboratories fails while the co-located one survives. A violation would therefore exclude classical gravity with homogeneous Gaussian noise, not every version of the hypothesis. The Gaussian assumption is the second weakest point, because strongly non-Gaussian noise of the same variance could have a different overlap.

The which-path reasoning underlying steps 2 to 5 is close to known arguments. What I have not seen stated is the virtual-probe step, the resulting supremum over s, and its kernel-free closed form. I did not carry out a literature search.

## Check report (separate AI call)
VERDICT: INVALID
NOVELTY: NOT FOUND

NOTES:

**Summary.** The core inequality (steps 1–5, with S̄_A as defined) survives as a conditional derivation. The submission fails because its headline example and falsification criterion do not follow from it. They contradict the stated freedom to have colored noise. A numerical lower bound is also rounded in the wrong direction.

**Fatal error: "Why it matters", item 4 (and the uses that share it).**
- The submission says a smaller total noise "in the band below about 1/T" would contradict the formulation. It also says whiteness is not needed. These are incompatible.
- The inequality bounds S̄_A = T∫df S_A(f) sinc²(πfT), which runs over all f. The main lobe |f|<1/T carries only about 90% of the sinc² weight. The rest lies at |f|>1/T, where S_A is unconstrained.

*Explicit counterexample within H1–H3:*
- For static B, take P_1 and P_2 Gaussian, differing only in their means, with a stationary, homogeneous, isotropic covariance. Set ρ_12(h) = √(p_1p_2 P_1(h)P_2(h)). This is positive and linear in the initial state, so it satisfies H1–H3.
- It suffices to treat one temporal mode structure. Let the force spectrum be S_A = ε→0 for |f|<1/T and S_1 for |f|>1/T.
- For any normalized function supported on [0,T], the energy fraction inside |f|<1/T is at most the largest prolate-spheroidal eigenvalue. At time-bandwidth product TW = 1 this is λ_0 ≈ 0.981 (recalled value). Only λ_0 < 1 matters.
- So the window covariance satisfies C ≥ (1−λ_0)S_1. The overlap for this force channel is then at least exp[−TδF²/(8(1−λ_0)S_1)].
- Choosing S_1 ≥ δF²/[8Γ(1−λ_0)], about 53 times the floor, gives V ≥ e^{−ΓT} from this channel with zero noise in the sensor band.
- For the sinc² statistic alone, S̄_A ≈ 0.90ε + 0.10S_1, so S̄_A exceeds the floor while the in-band noise vanishes.
- Optimizing the time weighting does not rescue the claim, because the λ_0 bound covers every weighting.
- For the full field, the same argument applies to a covariance that factorizes into a spatial kernel and this spectrum. The exponent is then at most 1/(1−λ_0) times that of white noise with S_1, so S_1 can be scaled up to keep V large.

The correct statement needs the total noise measured across every band with non-negligible sinc² weight, including the sidelobes, or an added whiteness or smoothness assumption. The example also never gives T, so its band is undefined.

**Same gap elsewhere.**
- *Headline and item 1.* "A quiet sensor anywhere caps the coherence of all static superpositions" holds only if its noise is known in the weighted average for the same T, including f→0.
- *Existing bounds.* A millihertz LISA Pathfinder spectral density is compared with molecules whose flight time is far shorter than 1 s. S̄_A there extends far above the millihertz band. The numerical non-conflict survives because the floor is tiny, but the comparison is not the one the inequality defines.
- *Converse.* Γ ≥ 2×10⁻¹⁹ s⁻¹ follows only for T matched to the LISA band or for white noise. The condition is written on S̄_a, but the number inserted is a band-limited measurement.
- The molecules are also in flight, with a time-dependent branch separation, so they violate the submission's input 4 (B static).

**Second, smaller error.** The example has D = 120.9 μm, 1/D² = 6.84×10⁷ m⁻² and 1/(Δ−D)² = 6.00×10⁷ m⁻². With Gm = 6.67×10⁻²⁵ m³ s⁻² this gives √S̄_a ≥ 9.6×10⁻¹⁷. The stated "≥ 1.0×10⁻¹⁶" is rounded up, so it exceeds what the inequality gives by about 4%. The force, 1.7×10⁻²⁴ N/√Hz, is correct for an M ≈ 1.75×10⁻⁸ kg gold sphere.

**Hypothesis strengthening.**
- Gaussianity, stationarity, homogeneity, isotropy and matter-independent variance are placed under "Hypothesis assumed" as its "precise formulation". They are not in hypothesis 19.
- They reappear in "Extra inputs", but are labelled "part of H2, H3". They should be kept separate from the hypothesis.
- The cited literature includes discrete jump models and potential-dependent diffusion, which fall outside H2–H3.
- Item 2's "ultralocal, Diósi-Penrose and colored-noise versions" is therefore true only for the restricted versions.

**Step by step.**
1. *Branch blocks:* correct. The vanishing contribution of the |1><2| block to ρ_11(h) follows from positivity plus no transitions, which the text does not spell out.
2. *2×2 positivity:* correct.
3. *Coarse-graining:* correct. It is data processing for the Bhattacharyya overlap.
4. *Mean and variance:* correct. T·S̄_A = ∫S_A[sin(πfT)/(πf)]². This uses H3 for equal variance and quasi-static means.
5. *Gaussian overlap:* correct, exp(−δ²/8σ²).
6. *Moving the probe:* follows from H3. It is translation invariance, not a separate physical result.
7. *Geometry:* correct. Δ ≥ 2D keeps both distances at least D. The small-Δ form G²m²Δ²/(2ΓD⁶) is correct.

- *Input 5 (total noise ≥ field noise):* a substantive assumption, since in classical-quantum dynamics momentum diffusion and field noise can be correlated. It is disclosed.
- *Dimensions:* correct.
- *Limits (Δ→0, G→0, Δ→∞, S̄→0):* correct.
- *Model checks:* I recomputed them. Ultralocal: Γ = 3m²/(16πNR³), S_a = 8πG²N/(5R), product 0.30. DP type: product 0.2375. The bound is 1/32. All correct. Both are white, so neither tests the colored-noise claim that fails.
- *Molecule floor 4.4×10⁻⁷³ and converse 2.2×10⁻¹⁹ s⁻¹:* arithmetic correct.

**Triviality.** For white noise with stationary kernels, the full-field bound is Γ ≥ (1/8)⟨δm|N⁻¹|δm⟩. The inequality is its Cauchy-Schwarz relaxation onto one test function (A's force functional at s). This is a corollary of the known matrix-kernel trade-off, but not a verbatim restatement. The finite-window and explicit two-sphere forms add some content.

**Searches.** I searched for decoherence-diffusion trade-offs, kernel-independent or translation-invariant force-noise bounds, which-path and field-distinguishability bounds, least decoherence, classical-gravity force-noise lower bounds, and sensor-spectrum versus coherence inequalities. I found no paper stating the virtual-probe, sup-over-s inequality. Long papers were read partially through a page summarizer. The Nature and PMC copies of the main paper did not load, so I read part of its arXiv mirror. NOT FOUND is therefore limited to what I could access.

**Closest prior work.**
- Oppenheim, Sparaciari, Šoda, Weller-Davies. General trade-off from positivity with arbitrary operator vectors, the argument that distinguishable field configurations reveal the branch, and the two-sided squeeze between test-mass acceleration variance and coherence of a different mass: https://arxiv.org/abs/2203.01982 ; https://www.nature.com/articles/s41467-023-43348-2
- Weak-field limit, where the trade-off is a matrix-kernel inequality: https://arxiv.org/abs/2307.02557
- Tilloy and Diósi, least decoherence with a general spatial kernel: https://arxiv.org/abs/1706.01856
- Angeli et al., lower bound on noise from any classical (LOCC) gravity, Markovian and linearized, with no link to a distant superposition: https://arxiv.org/abs/2501.13030
- Upper bounds on spacetime diffusion from low-force-noise experiments: https://arxiv.org/abs/2403.08912
- Renormalisation paper, acceleration noise versus coherence (search summary only): https://arxiv.org/abs/2402.17844
- Stochastic modes in postquantum classical gravity (search summary only): https://arxiv.org/abs/2605.05375
