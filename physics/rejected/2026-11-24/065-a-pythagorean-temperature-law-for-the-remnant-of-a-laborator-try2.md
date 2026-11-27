# A Pythagorean temperature law for the remnant of a laboratory-made universe

- Hypothesis: #65 Universes can be made in a laboratory ([file](../../hypotheses/065-universes-can-be-made-in-a-laboratory.md))
- Date: 2026-11-24
- Status: REJECTED by the AI check
- Novelty: see check

## Hypothesis assumed

I fix one formulation, the Farhi-Guth-Guven channel. Builders in an asymptotically flat region assemble a false-vacuum bubble whose wall is, at some moment, on their side and outside its own Schwarzschild radius. The bubble later passes by quantum tunnelling, at fixed exterior mass, to an inflating trajectory. The child pinches off and leaves a black hole of mass M on our side. The monopole channel is not treated.

The earlier try did not require the wall to have been on the builders' side. That requirement is now explicit, and it replaces the earlier ceilings with a stronger and simpler one.

## Result

Units: ħ = c = k_B = 1, G = M_Pl^-2. Let ρ be the child's initial vacuum energy density, H² = 8πGρ/3, σ > 0 the wall tension, κ = 4πGσ, and r_s = 2GM. Then

**r_s² (H² + κ²) < 1.**

Let T = 1/(4πr_s) be the remnant's initial Hawking temperature. Let T_dS = H/2π be the child's Gibbons-Hawking temperature. Let T_w = Gσ be the horizon temperature of an isolated planar wall of the same tension (Vilenkin wall, expansion rate 2πGσ). The bound is equivalent to

**T² > (T_dS/2)² + T_w².**

Consequences:

1. Entropy: with S_rem = πr_s²/G and S_dS = π/(GH²), S_rem/S_dS < H²/(H²+κ²).
2. Calorimetry: if an isolated remnant evaporates and energy E is detected, then 8πGρ/3 + (4πGσ)² < 1/(4G²E²). One number confines (H, κ) of an unobservable universe to a quarter disc of radius 1/(2GE).
3. Sharpness: for every H and κ, every M with r_s²(H²+κ²) < 1 admits a wall at rest on the builders' side, plus a separate unbounded trajectory. The kinematic bound therefore cannot be improved at any ratio κ/H.

## Why it matters

The child cannot be seen after pinch-off, but its remnant constrains its vacuum energy and wall tension jointly. The law does not depend on the uncertain tunnelling rate. It can refute a claim: a builder who claims (H, κ) is contradicted by a burst with E ≥ 1/(2G√(H²+κ²)).

Illustrations:

- **High-scale child.** For H = 5×10¹³ GeV, M < 1.5×10²⁴ GeV (about 2.7 g, 2.4×10¹⁴ J) and T > 3.9×10¹² GeV. With the rough photon-like lifetime 8×10⁻²⁶ s (M/g)³, an isolated remnant explodes within about 2×10⁻²⁴ s.
- **Long-lived remnant.** A remnant of at least 5×10¹⁴ g, the approximate mass that survives for the cosmic age, requires H < 0.27 GeV (ρ^(1/4) below about 1.1×10⁹ GeV) and σ^(1/3) below about 1.5×10¹² GeV.

## Logic

1. **Wall equation.** Let β_in and β_out be the proper normal derivatives of the areal radius r on the two sides of the wall, with the normal pointing toward the builders' exterior. The Israel condition is β_in - β_out = κr, with β_in² = 1 - H²r² + ṙ² and β_out² = 1 - r_s/r + ṙ². Subtracting squares and dividing by κr gives β_in + β_out = (r_s/r² - H²r)/κ. Hence, with A = H²+κ²,

   β_out = (r_s - A r³) / (2κr²).

2. **Meaning of visible.** In the builders' static exterior, β_out = (1 - r_s/r) dt/dτ. With r > r_s and future-directed motion this is positive, whether or not the wall is at rest.

3. **The bound.** At the visible moment, step 2 gives β_out > 0, so step 1 gives A r³ < r_s. Since r > r_s, A r_s³ < A r³ < r_s. Dividing by r_s gives A r_s² < 1.

4. **Transfer to the remnant.** Tunnelling preserves the exterior mass, so the remnant has the same r_s. If energy is radiated between the visible moment and pinch-off, the remnant is lighter and the bound still holds for it. Constancy of ρ and σ makes H and κ those of the child.

5. **Radial potential.** Squaring step 1 gives ṙ² = F(r) - 1, where

   F = [A²r² - 2(H²-κ²)r_s/r + r_s²/r⁴] / (4κ²).

   Put z = Ar³/r_s and g = (H²-κ²)/A. Then F is a positive constant times h(z) = z^(-4/3) - 2g z^(-1/3) + z^(2/3). Setting h' = 0 gives z² + gz - 2 = 0, which has one positive root z_m. Since -1 < g < 1, 1 < z_m < 2. Because h → ∞ at both ends, z_m is the unique minimum.

6. **Classical escape is blocked.** At z = 1, β_out = 0, so F = 1 - (1 - r_s/r) = r_s/r = (A r_s²)^(1/3) < 1. Hence z = 1 lies strictly inside the forbidden region. That region is an interval z_1 < z < z_2 with z_1 < 1 < z_2. The visible wall has z < 1, so it is on the bounded branch. Reaching the unbounded branch requires tunnelling.

7. **The remnant is a black hole with the child behind it.** On the unbounded branch z ≥ z_2 > 1, so β_out < 0. At its turning point β_out² = 1 - r_s/r_2 > 0, so r_2 > r_s. The wall is there on the far side of the Einstein-Rosen bridge, and our side keeps a hole of mass M.

8. **Sharpness.** Conversely let A r_s² < 1. Step 6 gives the turning point z_1 < 1. There β_out > 0 and β_out² = 1 - r_s/r_1, so r_1 > r_s and the wall is at rest and visible. Also β_in = β_out + κr_1 > 0 and β_in² = 1 - H²r_1², so r_1 < 1/H and the interior is a regular ball of de Sitter space. The unbounded branch exists by step 6.

9. **Translation.** r_s = 1/(4πT), so A r_s² < 1 reads 16π²T² > H² + κ². Using H = 2πT_dS and κ = 4πT_w gives T² > T_dS²/4 + T_w². Consequence 1 is r_s²H² < H²/A. Consequence 2 uses E ≤ M.

10. **Checks.**
    - Dimensions: H and κ = 4πGσ are inverse lengths (σ has dimension mass³, G mass⁻²), so A r_s² is dimensionless. Gσ is a temperature.
    - κ → 0: M < 1/(2GH) = (4π/3)ρH⁻³, the vacuum energy in one Hubble volume.
    - H → 0, done independently: a shell at rest with flat interior has β_out = 1 - κr and M = 4πσr² - 8π²Gσ²r³. Visibility needs r < 1/κ. M increases up to r = 4/(3κ), so M < M(1/κ) = 2πσ/κ² = 1/(8πG²σ), i.e. r_s < 1/κ, as claimed. The known maximum mass of bounded solutions, 4/(27πG²σ), is larger, as it must be.
    - G → 0 at fixed ρ, σ: the ceiling on M diverges, as expected without gravity.
    - Existing bounds: S_rem < S_dS is the known entropy puzzle of these geometries, reproduced here with a sharper factor and not resolved. No observational bound is violated, since the result only restricts parameters.

## Where the hypothesis is used

The inequality in step 3 is kinematic and also holds for a visible bubble that simply collapses. The hypothesis supplies the rest. By step 6 no visible bubble of this kind reaches the unbounded branch classically, so without the tunnelling event there is no child to constrain. Fixed-mass tunnelling (step 4) and the resulting geometry (step 7) make the observed hole the remnant of a child with parameters (H, κ). Only then is a measured T or E a statement about another universe. An ordinary black hole satisfies no such law.

## Extra inputs

- General relativity, Birkhoff's theorem, Israel junction conditions: standard.
- Spherical symmetry, thin wall, constant σ > 0 and ρ > 0, vacuum just outside the wall, negligible cosmological constant outside: assumed.
- Wall on the builders' side with r > r_s at some moment: assumed, part of the fixed formulation. A nonsingular assembly process up to that moment: assumed.
- Semiclassical regime, H and κ well below M_Pl and M well above M_Pl: assumed.
- Equal exterior mass before and after tunnelling: standard within the model.
- Hawking, Gibbons-Hawking and Vilenkin-wall temperatures, Bekenstein-Hawking entropy: standard.
- Isolated remnant with no added energy, needed for consequence 2 and the lifetimes: assumed.
- Lifetime coefficient and survival mass depend on particle content: assumed estimates, illustration only.
- H = 5×10¹³ GeV as a high-scale example, roughly the tensor upper limit on our own inflation: illustration only.

## Weakest step

Step 4: that tunnelling to the far side really occurs at fixed mass and leaves a regular exterior. The Euclidean interpolating geometry of Farhi, Guth and Guven is not an ordinary manifold, and the entropy deficit in consequence 1 leads some to doubt the process in quantum gravity. The law can fail for thick walls, tension or ρ that change after the visible moment, charged or rotating exteriors, monopole seeds, matter outside the wall that adds mass, or bubbles formed wholly behind a horizon. Sharpness is kinematic only; it says nothing about rates.

Within the stated model, steps 1 to 8 are exact. The underlying mass scale, at which β_out changes sign at the turning point, is known in the thin-wall literature. What I have not seen stated is the temperature sum rule, the sharpened entropy ratio and the quarter-disc bound, but I did no literature search. This is a derivation, not a proof.

## Check report (separate AI call)
VERDICT: INVALID
NOVELTY: KNOWN
NOTES:

I found no algebraic error in steps 1–10. The result fails the two other tests: the hypothesis is not used, and the result restates a known mass threshold in new variables.

**Step-by-step check (derivation, not a proof)**

1. **Step 1, correct.** β_in² − β_out² = r_s/r − H²r². Dividing by κr and combining with β_in − β_out = κr gives β_out = (r_s − Ar³)/(2κr²).
2. **Step 2, correct.** β_out = f dt/dτ is positive in the builders' static exterior.
3. **Step 3, correct but one line.** β_out > 0 and r > r_s give Ar_s² < 1.
4. **Step 4, conditional.**
   - Monotonicity under mass loss holds. Mass gain breaks the bound, and the author says so.
   - Fixed-mass tunnelling with a regular exterior is assumed, not derived. The author names it as the weakest step.
5. **Step 5, correct.** I rederived F. The cross term is −2(A − 2κ²)r_s/r = −2(H² − κ²)r_s/r. h' = 0 gives z² + gz − 2 = 0, and z_m is in (1,2).
6. **Step 6, correct.** F(z=1) = r_s/r = (Ar_s²)^(1/3), which is below 1.
7. **Step 7, correct as geometry.** At z_2, β_out < 0 and r_2 > r_s. It places the wall beyond the bridge. It does not show that a transition there happens.
8. **Step 8, correct.** r_1 > r_s, and β_in > 0 with β_in² = 1 − H²r_1² gives r_1 < 1/H. This shows only that both classical branches exist.
9. **Step 9, correct.** 16π²T² > 4π²T_dS² + 16π²T_w². The entropy ratio and the E ≤ M consequence follow.
10. **Step 10, correct.**
    - Dimensions agree.
    - H → 0: M = 4πσr² − 8π²Gσ²r³, M(1/κ) = 1/(8πG²σ), and the maximum is 4/(27πG²σ).
    - κ → 0: M < 1/(2GH).
    - Numbers: 1.49×10²⁴ GeV, 2.7 g, T > 3.98×10¹² GeV, lifetime about 1.5×10⁻²⁴ s; H < 0.266 GeV, ρ^(1/4) ≈ 1.06×10⁹ GeV, σ^(1/3) ≈ 1.47×10¹² GeV. All agree with the text.
    - Existing bounds: S_rem < S_dS agrees with the known entropy puzzle.

**Why INVALID**

A. **The hypothesis is not used in the inequality.**
   - The submission concedes that step 3 "also holds for a visible bubble that simply collapses". The bound needs only Israel matching, the sign of β_out and r > r_s.
   - If no laboratory universe is possible, the inequality, its temperature form, the mass ceiling and kinematic sharpness (step 8) are all unchanged.
   - The hypothesis only relabels H and κ as "the child's" and the hole as "the remnant". A collapsed, childless bubble obeys the same law, so a measured T or E cannot distinguish the two cases.
   - "An ordinary black hole satisfies no such law" is therefore misleading. A hole formed by collapse of the same visible bubble does satisfy it.

B. **The restriction comes from an added premise.**
   - "The wall was on the builders' side with r > r_s" is the physical input that yields the bound. It is not in the hypothesis, which states only that a bubble or monopole can be triggered to inflate.
   - The author declares it honestly, but folds it into the "fixed formulation". It should be listed only as an extra assumption.
   - It also leaves out the monopole channel, which is the subject of the cited source, gr-qc/0602084.

C. **The result is a restatement.**
   - r_s²(H²+κ²) < 1 is M < M_S, where M_S is the mass at which β_out changes sign at the turning point. The submission admits this scale is known.
   - The rest is substitution: r_s = 1/(4πT), H = 2πT_dS, κ = 4πT_w. No thermal argument is made. The "Pythagorean" form is just A = H² + κ².
   - The entropy ratio is r_s²H² < H²/A, and the quarter disc is r_s ≥ 2GE. Neither adds content beyond M < M_S.

**Extra assumptions needed, separate from the hypothesis:** general relativity, Birkhoff's theorem and Israel matching; exact spherical symmetry; thin wall with constant σ and ρ; vacuum, neutral, asymptotically flat exterior; visible wall with r > r_s; nonsingular assembly; semiclassical regime; fixed-mass tunnelling with a regular exterior; no accretion; standard Hawking evaporation. Spherical symmetry is a substantive assumption: Aguirre and Johnson find expanding false-vacuum bubbles unstable to non-spherical perturbations, with consequences for this mechanism. The submission does not mention that.

**Searches and closest prior work**

I searched for the Blau–Guendelman–Guth and Farhi–Guth–Guven sign-change mass, β_out thresholds, remnant temperature and entropy bounds, and vacuum-bubble critical masses. I read the papers below through an automated page extractor, some only in part. One further arXiv number I tried was an unrelated paper.

- https://arxiv.org/abs/hep-th/0510046 (Freivogel et al.): same thin-wall formula, β_o = −(1+λ+κ²)R/(2κ) + μ/(2κR²). The AdS "1" is absent for a flat exterior, giving step 1 and the zero at R³ = r_s/(H²+κ²). It also states the black-hole versus de Sitter entropy inequality.
- https://arxiv.org/abs/gr-qc/0512034 (Aguirre and Johnson, "Two Tunnels to Inflation"): defines M_S as the mass where β changes sign on the potential, and says tunnelling through a wormhole occurs for M < M_S in the relevant case. The extractor found no closed form for M_S.
- https://arxiv.org/abs/gr-qc/0508093 (Aguirre and Johnson): one-bubble spacetimes, the sign change of β, and the instability.
- https://arxiv.org/abs/1512.01819 (Garriga, Vilenkin and Zhang): critical mass with H_+² = H_b² + 4H_σ². Since H_σ = 2πGσ, this is H² + κ², the same quadrature sum. Its M_cr is the top-of-barrier mass, not M_S.
- https://arxiv.org/abs/0803.0268: a breathing bubble outside the horizon and an expanding one beyond it.
- https://arxiv.org/abs/gr-qc/0602084: the hypothesis source, on monopoles.
- Blau, Guendelman and Guth, Phys. Rev. D 35, 1747 (1987), and Farhi, Guth and Guven, Nucl. Phys. B339, 417 (1990): the primary sources. I could not open their full text. From memory, the first defines M_S; I did not verify this.

KNOWN applies to the core bound. Setting r = r_s in the published β_out = 0 condition gives it in one line. I did not find the temperature form, the sharpened entropy factor or the quarter-disc wording verbatim, and I did not see the closed form Ar_s² = 1 printed in the texts I could read.
