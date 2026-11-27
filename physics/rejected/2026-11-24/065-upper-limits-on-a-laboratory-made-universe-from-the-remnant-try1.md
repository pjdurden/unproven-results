# Upper limits on a laboratory-made universe from the remnant it leaves behind

- Hypothesis: #65 Universes can be made in a laboratory ([file](../../hypotheses/065-universes-can-be-made-in-a-laboratory.md))
- Date: 2026-11-24
- Status: REJECTED by the AI check
- Novelty: see check

## Hypothesis assumed

I fix this formulation (Farhi-Guth-Guven channel). Builders in an asymptotically flat region make a false-vacuum bubble that begins on a bounded trajectory, with no initial singularity needed. It tunnels at fixed exterior mass M to an unbounded, inflating trajectory. The child pinches off, leaving a black hole of mass M on our side. The monopole-seeded version is not treated.

## Result

Units: ħ = c = k_B = 1, with G = M_Pl^-2. Let H be the child's initial Hubble rate (H² = 8πGρ/3), σ the wall tension, κ = 4πGσ, and r_s = 2GM. Then r_s < r_c(H, κ), where r_c is given exactly by a parameter 1 < z < 2:

- (κ/H)² = (z-1)(z+2) / [(2-z)(z+1)]
- (r_c H)² = 4(z+2)³(2-z) / [27(z+1)²]

Universal corollaries, valid for any H, σ > 0:

1. M < 1/(2GH).
2. M < 16/(27Gκ) = 4/(27πG²σ).
3. The remnant's Hawking temperature T = 1/(4πr_s) obeys **T > T_dS/2**, where T_dS = H/2π is the child's Gibbons-Hawking temperature. The factor 1/2 is the best possible kinematic bound: it is approached as M → M_c and σ → 0.
4. If the isolated remnant evaporates and an energy E is detected, then E ≤ M, so **H < 1/(2GE) and σ < 4/(27πG²E)**. One calorimetric number therefore bounds two microscopic properties of a universe that can no longer be observed.

## Why it matters

The child is causally inaccessible after pinch-off, but its birth certificate is not. The bounds hold whatever the tunnelling rate is, provided the event happened. They can refute a claimed creation event: a builder who claims (H, σ) is contradicted by a burst with E ≥ r_c/(2G).

Illustrations:

- **High-scale child.** For H = 5×10¹³ GeV, roughly the upper limit inferred for our own inflation from primordial tensor bounds, M < 1.5×10²⁴ GeV, about 2.7 g or 2.4×10¹⁴ J. Also T > 4×10¹² GeV. With the rough photon-like lifetime 8×10⁻²⁶ s (M/g)³, the remnant lasts less than about 2×10⁻²⁴ s.
- **Long-lived remnant.** A remnant of at least 5×10¹⁴ g, the approximate mass that survives for the present cosmic age, requires H < 0.27 GeV, or ρ^(1/4) below about 10⁹ GeV. A higher-scale child cannot leave a remnant that lives that long without accretion.

## Logic

1. **Wall equation.** With interior de Sitter function 1 - H²r² and exterior 1 - r_s/r, the Israel condition is β_in - β_out = κr, where β_in² = 1 - H²r² + ṙ² and β_out² = 1 - r_s/r + ṙ². Dividing β_in² - β_out² by κr and solving gives

   β_out = [r_s/r² - (H²+κ²)r] / (2κ).

2. **Radial motion.** Put A = H²+κ², g = (H²-κ²)/A and z = Ar³/r_s. Squaring step 1 gives ṙ² = F(r) - 1 with

   F = [r_s^(2/3) A^(4/3) / (4κ²)] h(z), h(z) = z^(-4/3) - 2g z^(-1/3) + z^(2/3).

3. **Unique barrier top.** h' = 0 gives z² + gz - 2 = 0. This has one positive root, z_m = [-g+√(g²+8)]/2. Since -1 < g < 1, we have 1 < z_m < 2. Because h → ∞ at both ends, z_m is the global minimum of h. From here on, the z in the Result is z_m.

4. **Mass ceiling.** A bounded trajectory and a separate unbounded one exist only if min F < 1. If min F > 1, no turning point exists. If min F = 1, the bounded and unbounded regions meet at a static point and there is no finite barrier to tunnel through. Hence r_s < r_c, where

   r_c² = 64κ⁶ / [A⁴ h(z_m)³].

5. **Eliminate g.** From g = (2-z²)/z:
   - 1-g = (z-1)(z+2)/z
   - 1+g = (2-z)(z+1)/z
   - h = 3z^(-4/3)(z²-1)

   Using κ² = A(1-g)/2 and H² = A(1+g)/2, one gets (r_cH)² = 4(1-g)³(1+g)/h³, which reduces to the stated expression. The ratio (1-g)/(1+g) gives the stated (κ/H)².

6. **H bound.** The logarithmic derivative of (r_cH)² is 3/(z+2) - 1/(2-z) - 2/(z+1). For z > 1, 3/(z+2) < 2/(z+1), so it is negative. The value at z = 1 is 1. Thus r_cH < 1, which gives corollary 1.

7. **σ bound.** Multiplying the two formulas gives (r_cκ)² = 4(z+2)⁴(z-1) / [27(z+1)³]. Its logarithmic derivative is 4/(z+2) + 1/(z-1) - 3/(z+1). On 1 < z < 2 the first two terms each exceed 1, while the last is below 3/2 in magnitude, so it is positive. The limit at z = 2 is 1024/729. Thus r_cκ < 32/27, which gives corollary 2.

8. **The remnant really is a black hole on our side.** At the outer turning point z > z_m > 1. Step 1 gives β_out = (r_s/r²)(1-z)/(2κ) < 0 there, and β_out stays negative as r grows. At the turning point β_out² = 1 - r_s/r, so r ≥ r_s. The wall is therefore on the far side of the Einstein-Rosen bridge, and our side sees only a hole of mass M. Corollary 3 follows from r_s < 1/H, and corollary 4 from energy conservation.

9. **Checks.**
   - Dimensions: H and κ are inverse lengths, so all ratios and products above are dimensionless. 1/(GH) is a mass and σ has dimension mass³.
   - κ → 0: z ≈ 1 + 2κ²/(3H²), so r_cH ≈ 1 - κ²/(3H²). At κ = 0, M_c = 1/(2GH) = (4π/3)ρH⁻³, the vacuum energy in one Hubble volume.
   - H → 0, done directly: F = r_s²/(4κ²r⁴) + r_s/(2r) + κ²r²/4. The minimum is at r³ = 2r_s/κ², where F = 9κ²r²/16. Setting F = 1 gives r = 4/(3κ) and r_s = 32/(27κ), matching step 7.
   - Existing bounds: r_s < H⁻¹ means the remnant's Bekenstein-Hawking entropy is below the child's de Sitter entropy. This is the known entropy puzzle for such geometries, reproduced here rather than resolved. No observational bound is violated, since the result only restricts parameters.

## Where the hypothesis is used

Step 4 uses the bounded-to-unbounded transition at fixed M: without such an event, nothing forces M < M_c. The premise that a child formed is what turns a property of the remnant into a statement about the child's H and σ. Step 8 and corollary 4 use pinch-off with a remnant left behind. An ordinary black hole implies none of these limits.

## Extra inputs

- General relativity, Birkhoff's theorem and Israel junction conditions: standard.
- Spherical symmetry, thin wall with constant tension σ > 0, constant ρ inside, vacuum outside near the wall, asymptotically flat exterior with negligible cosmological constant: assumed.
- Semiclassical regime, H and κ well below M_Pl and M well above M_Pl: assumed.
- Energy conservation, so M is equal before and after tunnelling: standard within the model.
- The bounded trajectory's early small-r part is replaced by a nonsingular assembly process: assumed.
- Hawking temperature: standard semiclassical result.
- Isolated remnant with no accretion or added energy; needed only for corollary 4 and lifetimes: assumed.
- The evaporation lifetime coefficient depends on particle content; used only for illustration: assumed estimate.
- Tensor bound on our own inflationary H: standard observational input, illustration only.

## Weakest step

The premise that bounded-to-unbounded tunnelling leaves a regular exterior of the same mass M. The Euclidean interpolating geometry of Farhi, Guth and Guven is not an ordinary manifold, and the entropy deficit in step 9 leads some to doubt that the process exists in quantum gravity. If it happens by another channel (strongly time-dependent tension, thick wall, charged or rotating exterior, monopole seed, or a classical evolution violating the usual energy conditions), the numerical ceilings need not hold. Conditional on the stated model, steps 1 to 8 are exact algebra, with corollary 3 adding the Hawking formula and corollary 4 the isolation assumption. This is a derivation, not a proof. I have not seen the parametric form or the paired bounds from E stated, but I did not do a literature search. The underlying critical mass and the ordering r_s < H⁻¹ are known features of thin-wall models.

## Check report (separate AI call)
VERDICT: INVALID

NOVELTY: NOT FOUND (the full set of bounds was not found; the critical mass behind them is KNOWN)

NOTES:

**Step 1 (wall equation): correct.** β_in² − β_out² = r_s/r − H²r². Dividing by κr and solving gives the stated β_out, with κ = 4πGσ.

**Step 2 (radial motion): correct.** F = {r_s²/r⁴ − 2r_s(A−2κ²)/r + A²r²}/(4κ²), and A − 2κ² = gA. This reproduces h(z).

**Step 3 (barrier top): correct.** h′ = 0 gives z² + gz − 2 = 0. The limits g = 1 and g = −1 give z = 1 and z = 2.

**Step 4 (mass ceiling): algebra correct, with a gap against the stated hypothesis.**
- r_c² = 64κ⁶/(A⁴h³) is correct.
- At z = 1, F = (r_s²A)^{1/3}. For (H²+κ²)^{-1/2} < r_s < r_c this exceeds 1, so z = 1 lies in a classically allowed region. Since z = 1 < z_m, it is on the bounded branch.
- The bounded wall then turns at z > 1, where β_out < 0. It is already behind the Einstein-Rosen bridge before any tunnelling. Aguirre and Johnson describe such bounded solutions as always hidden behind the black hole horizon.
- The hypothesis fixed by the author has builders in an asymptotically flat region making the bubble. That natural reading, with the turning point on their side, gives the stricter r_s ≤ (H²+κ²)^{-1/2}. The submission never separates the two cases.
- The r_c ceiling remains a valid upper bound. However, its upper window is not shown to be reachable by builders, so it is not sharp for the stated scenario. Corollary 2 would improve from 32/27 to 1 in r_sκ.
- The factor 1/2 in corollary 3 survives, since both ceilings tend to 1/H as σ → 0. The stated approach via M → M_c, however, runs through this unaddressed window.

**Step 5 (elimination of g): correct.** I rederived h, (r_cH)² and (κ/H)².

**Step 6 (H bound): ERROR.**
- The submission states: "For z > 1, 3/(z+2) < 2/(z+1)". This is false, and the inequality goes the other way.
- 3/(z+2) − 2/(z+1) = (z−1)/[(z+2)(z+1)] > 0 for all z > 1. At z = 1.5, 0.857 > 0.800.
- The argument for monotonicity is therefore invalid as written. Corollaries 1 and 3, and the H half of corollary 4, rest on it.
- The conclusion can be repaired: 1/(2−z) > 1, while (z−1)/[(z+2)(z+1)] < 1/12 on (1,2). The derivative is therefore negative and r_cH < 1 is true.
- The submission claims steps 1 to 8 are "exact algebra", but this step asserts a false inequality.

**Step 7 (σ bound): correct.** (r_cκ)² = 4(z+2)⁴(z−1)/[27(z+1)³]. The first two terms of the derivative exceed 1 and the third is below 3/2. The limit is 1024/729, so r_cκ < 32/27.

**Step 8 (black hole on our side): the statement about the outer turning point is correct.** It does not examine the inner turning point (see step 4).

**Step 9 and checks: correct.**
- Dimensions are consistent.
- κ → 0: z − 1 ≈ 2κ²/(3H²) and r_cH ≈ 1 − κ²/(3H²).
- H → 0: F_min = 9κ²r²/16, r = 4/(3κ), r_s = 32/(27κ).
- r_s < 1/H reproduces the known entropy ordering. No observational bound is violated.

**Numbers: one minor error.**
- M < 1.49×10²⁴ GeV (2.66 g, 2.4×10¹⁴ J) and lifetime about 1.5×10⁻²⁴ s are correct.
- H < 0.27 GeV and ρ^{1/4} ≈ 1.06×10⁹ GeV are correct to the stated precision.
- "T > 4×10¹² GeV" is rounded the wrong way. H/(4π) = 3.98×10¹² GeV, so the strict bound does not support it.

**Hypothesis use and triviality.** The fixed-mass transition is genuinely used. The extra assumptions are mostly listed separately, apart from the missing restriction in step 4. The core, M < M_c, is the known critical mass. The new content is a parametrization plus two optimized bounds and a restatement as E ≤ M.

**Search.** I ran four web searches: the critical mass formula; a Farhi-Guth-Guven remnant temperature/evaporation bound; laboratory-universe signatures from mini black holes; and r_s versus 1/H entropy ordering. I read the hypothesis source abstract and, through a page-summarizing tool, two Aguirre-Johnson papers. I could not read the text of 1801.04539 or Blau-Guendelman-Guth itself. NOT FOUND is therefore limited to what I could search.

Closest prior work:
- [Aguirre & Johnson, Dynamics and instability of false vacuum bubbles](https://arxiv.org/abs/gr-qc/0508093): same potential, maximum mass of bound solutions, numerical M_max values, and the bounded solution hidden behind the horizon.
- [Aguirre & Johnson, Two Tunnels to Inflation](https://arxiv.org/abs/gr-qc/0512034): catalog of thin-wall solutions and the M_S and M_CRIT distinction.
- [Ansoldi & Guendelman, Child Universes in the Laboratory](https://arxiv.org/abs/gr-qc/0611034): critical mass for laboratory creation.
- [Ansoldi, Merali & Guendelman, From Black Holes to Baby Universes](https://arxiv.org/abs/1801.04539): per the search summary, discusses telling a baby-universe black hole from an ordinary one by its radiation. I did not confirm this in the text.
- [Sakai et al., The universe out of a monopole in the laboratory?](https://arxiv.org/abs/gr-qc/0602084): the hypothesis source, on the monopole channel.
