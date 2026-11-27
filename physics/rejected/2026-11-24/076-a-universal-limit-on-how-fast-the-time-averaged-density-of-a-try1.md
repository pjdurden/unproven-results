# A universal limit on how fast the time-averaged density of a wave dark matter halo can fall around any point

- Hypothesis: #76 Dark matter is a galaxy-sized quantum wave ([file](../../hypotheses/076-dark-matter-is-a-galaxy-sized-quantum-wave.md))
- Date: 2026-11-24
- Status: REJECTED by the AI check
- Novelty: see check

## Hypothesis assumed
Dark matter is one free, nonrelativistic boson species of mass m (about 1e-22 to 1e-20 eV) described by a classical complex wave ψ, with mass density ρ_inst = |ψ|², obeying

iħ ∂ψ/∂t = −(ħ²/2m) ∇²ψ + mΦψ.

Φ is the total gravitational potential per unit mass, including dark matter, stars and gas. "Free" means no non-gravitational interaction. This is the precise formulation used.

## Result
**Regime.** Φ is static. ψ is a superposition of finitely many discrete modes of any angular momentum, with arbitrary amplitudes and phases. Let ε_max be the largest specific energy of any populated mode (mode energy divided by m). Let ρ(x) be the infinite-time average of |ψ|². No spatial symmetry is assumed.

**Claim.** Take any point x₀ and radius R such that Φ is Hölder continuous, hence bounded, on the closed ball of radius R about x₀. Choose any k > 0 satisfying

k² ≥ (2m²/ħ²) sup over the ball of [ε_max − Φ].

Then the average of ρ over the sphere of radius r about x₀ obeys

**⟨ρ⟩_r ≥ ρ(x₀) [ sin(kr)/(kr) ]², for 0 < r ≤ R and kr ≤ π.**

If every populated mode is bound in a potential with Φ → 0 at infinity, then ε_max < 0. One may then take k = m v_esc/ħ, where v_esc² = 2 sup|Φ| over the ball is the squared largest escape speed there (taking sup|Φ| > 0 and Φ ≤ 0).

**Corollary (half-density radius).** In the bound case, let r_½ be any radius at which ⟨ρ⟩_r ≤ ρ(x₀)/2, with v_esc the largest escape speed in the closed ball of radius r_½, and Φ Hölder continuous there. Then

r_½ ≥ 1.39 ħ/(m v_esc).

For a 50 km/s maximum escape speed this gives r_½ ≥ 24 pc at m = 2.2e-21 eV, and r_½ ≥ 5.3 pc at m = 1e-20 eV.

## Why it matters
The bound does not assume that the core is a ground-state soliton, that the halo is spherical, or that it is relaxed in any particular way. It covers excited and multimode halos, and potentials partly made by baryons, within the stated regime. It applies at every point, so it also restricts off-center persistent clumps. It uses an escape-speed bound in place of a fitted core profile. If ρ and v_esc were known, a violation would rule out this mass for a halo in the stated regime.

## Logic
1. **Time average.** Group modes with equal energy into one function ψ_j, with Hψ_j = mε_jψ_j and distinct ε_j. This is allowed because any combination of degenerate modes is again an eigenfunction. Then ψ = Σ_j ψ_j exp(−imε_jt/ħ). Cross terms between distinct energies average to zero, so ρ = Σ_j |ψ_j|².

2. **Laplacian of ρ.** The mode equation is ∇²ψ_j = (2m²/ħ²)(Φ − ε_j)ψ_j. Set P = Σ_j |∇ψ_j|². Then
 ½∇²ρ = P + (2m²/ħ²) Σ_j (Φ − ε_j)|ψ_j|² ≥ P − k²ρ on the ball,
 because ε_j ≤ ε_max for every j.

3. **Gradient bound.** Since ∇ρ = 2 Re Σ_j ψ_j* ∇ψ_j, Cauchy-Schwarz gives |∇ρ|² ≤ 4ρP.

4. **Inequality for the amplitude.** Let u = (ρ + δ²)^½ with δ > 0, which is smooth enough even at zeros of ρ. Then
 ∇²u = ∇²ρ/(2u) − |∇ρ|²/(4u³) ≥ (1/u)[P − k²ρ − Pρ/u²] ≥ −k²ρ/u ≥ −k²u.
 The last two steps use ρ ≤ u².

5. **Spherical mean.** Let w(r) be the mean of u over the sphere of radius r about x₀. The mean of ∇²u is (1/r)(rw)''. With g = rw,
 g'' + k²g ≥ 0, g(0) = 0, g'(0) = u(x₀).

6. **Sturm comparison.** Let h = sin(kr), so h'' = −k²h and h ≥ 0 for kr ≤ π. Then (g'h − gh')' = h(g'' + k²g) ≥ 0. The bracket vanishes at r = 0, so it is nonnegative and g/h is nondecreasing for 0 < kr < π. As r → 0, g/h → u(x₀)/k. Hence w(r) ≥ u(x₀) sin(kr)/(kr). At kr = π the right side is zero and the inequality is trivial.

7. **Return to density.** By Jensen, w² ≤ ⟨u²⟩_r = ⟨ρ⟩_r + δ². Both sides in step 6 are nonnegative, so ⟨ρ⟩_r + δ² ≥ [ρ(x₀) + δ²][sin(kr)/(kr)]². Letting δ → 0 proves the claim within the assumptions.

8. **Bound case.** If ε_max < 0, then ε_max − Φ < −Φ = |Φ|, so k² = 2m² sup|Φ|/ħ² = (m v_esc/ħ)² is admissible.

9. **Corollary.** If ρ(x₀) = 0 the half-density condition carries no scale, so take ρ(x₀) > 0. The function sin(s)/s decreases on (0, π) and equals 1/√2 at s = 1.3916. If k r_½ < 1.39, the claim would give ⟨ρ⟩ > ρ(x₀)/2 at r_½, a contradiction. Numerically ħ/m = 19.17 kpc km/s × (1e-22 eV/m). Division by 50 km/s gives 17.4 pc and 3.83 pc for the two masses. Multiplying by 1.39 gives 24.2 pc and 5.33 pc, rounded down above.

10. **Checks.**
 - *Dimensions:* ħ/m is length²/time, so m v/ħ is an inverse length and kr is dimensionless.
 - *Saturation:* in a region of constant Φ, take the single s-wave mode ψ ∝ sin(kr)/r with k² = 2m²(ε − Φ)/ħ². The claim is an equality about its center, so the functional form cannot be improved in general.
 - *Particle limit:* as ħ/m → 0, k → ∞ and the range r ≤ π/k shrinks to zero. No restriction survives.
 - *Soliton:* in units ħ = m = 1 with central amplitude 1, take ∇²χ = 2(V − γ)χ and ∇²V = χ². The ground state has approximately V(0) = −1.34, γ = −0.65 and half-density radius 1.31. Then k r_½ is about 1.54 using ε_max = γ, and about 2.1 using the escape speed. Both exceed 1.39.
 - *Existing bound:* m = 2.2e-21 eV is used as the edge of the quoted dwarf constraint. The corollary gives a minimum length of tens of parsecs at 50 km/s. It is one-sided and predicts no core larger than this, so it does not conflict with that constraint.

## Where the hypothesis is used
- Step 1 needs a wave with discrete modes, whose average density is a sum of |ψ_j|².
- Step 2 uses the wave equation to tie the curvature of ρ to m²/ħ². Collisionless particles have no such relation: their static density in a smooth bounded potential can vary over arbitrarily short distances, for example a thin shell made from nearly circular orbits. The result therefore fails for particle dark matter.
- The single mass m and the absence of other interactions fix k. The mass range gives the parsec-scale numbers.

## Extra inputs
- Nonrelativistic classical-field (Schrödinger) description with density |ψ|²: standard.
- Static Φ: assumed. It is exact for a single self-consistent stationary state, and approximate for a multimode halo that sources its own fluctuating potential.
- Finitely many populated discrete modes: assumed.
- Infinite-time average used for ρ: assumed. Instantaneous interference granules are not covered.
- Φ Hölder continuous on the closed ball, so modes are twice continuously differentiable there (elliptic regularity): regularity assumed, theorem standard. A point-mass black hole inside the ball is excluded.
- For the escape-speed form: isolated system, Φ ≤ 0, Φ → 0 at infinity, all populated modes bound: assumed. With unbound modes or an external field one must use ε_max.
- Cauchy-Schwarz, Jensen and Sturm comparison: standard mathematics. Steps 2 to 4 are the analogue of the known Hoffmann-Ostenhof type inequality for the square root of an electron density: standard.
- Numerical ground-state soliton values in step 10: standard, used only as a check.
- 50 km/s: assumed illustrative value, not a measurement.

## Weakest step
Step 1, the static potential. In a real multimode halo, granules and core oscillations make Φ time dependent, so modes are not exactly stationary and the cross-correlation of fluctuations in Φ and |ψ|² is dropped. No error estimate for this is derived, and the effect may be of order one where a self-gravitating core oscillates strongly. The claim is therefore restricted to static Φ. A finite observation time would also leave residual interference, so applying the result to data requires a separate estimate of averaging. I have not seen this bound stated for wave dark matter, but I made no literature search.

## Check report (separate AI call)
VERDICT: INVALID

NOVELTY: NOT FOUND

NOTES:

**Summary.** I found no error in the main inequality or in the numerical corollary, apart from small unstated qualifications. The submission does contain a definite error in the soliton check (step 10). It uses γ = −0.65 together with V(0) = −1.34, which mixes two different zero points of the potential. The value k r_½ ≈ 1.54 that follows is wrong; the correct value is 1.49. Because VALID requires no error or gap, the verdict is INVALID. The error is local and repairable, and it does not refute the bound.

**The error (step 10, soliton check)**

The system is ∇²χ = 2(V − γ)χ, ∇²V = χ², χ(0) = 1, and V → 0 at infinity. The last condition is required because the submission quotes V(0) = −1.34 and then uses the escape speed.

1. Hui et al. (2016), Appendix B, gives for the ground state in (GMm/ħ)² units: ε₀ = 0.16277, φ₀ = 0.3155, and central density 0.00440.
2. With ∇²V = χ², the total mass is GM = ∫χ²r²dr ≡ M. Setting χ(0) = 1 gives 4π(0.00440)M⁴ = 1, so M = 2.062.
3. Then V(0) = −0.3155 M² = −1.342, which matches the submission.
4. γ = −0.16277 M² = **−0.692, not −0.65**.
5. The number 0.65 is γ − V(0). Davies & Mocz (arXiv:1908.04790) impose V(0) = 0 and tabulate γ̂ = 0.6495 at M̂ = 2.0622. With V(∞) = 0 this becomes γ = 0.6495 − 1.342 = −0.692, consistent with step 4.
6. Consequence:
 - Correct: ε_max − Φ(0) = 0.6495, k = √1.299 = 1.140, and k r_½ = 1.140 × 1.31 = **1.49**.
 - Submission: ε_max − Φ(0) = 0.69, k = 1.175, giving 1.54.
 - The correct margin over 1.39 is about 7%, not the claimed 11%. The check still passes.
7. Independent test from the curvature at the center, using the Schive fit χ = (1 + 0.091 r²/r_c²)⁻⁴ with r_c = 1.31. It gives ∇²χ(0) = −1.27, so V(0) − γ ≈ −0.64. This supports −0.65 and not −0.69.

The submission lists these values as "standard" inputs. The set (−1.34, −0.65) is not a solution of the stated system. The second figure, k r_½ ≈ 2.1 from the escape speed, is correct: √(2 × 1.342) × 1.31 = 2.15.

**Step by step (a derivation, not a proof)**

1. *Time average.* Correct. Grouping degenerate modes removes the cross terms, and with finitely many modes the average exists.
2. *Laplacian.* ∇²ψ_j = (2m²/ħ²)(Φ − ε_j)ψ_j is right for H = −ħ²∇²/2m + mΦ with eigenvalue mε_j. Then ½∇²ρ = P + (2m²/ħ²)Σ(Φ − ε_j)|ψ_j|² ≥ P − k²ρ. Correct, including where ε_max < Φ.
3. *Gradient.* |∇ρ| ≤ 2Σ|ψ_j||∇ψ_j| ≤ 2√(ρP). Correct for complex ψ_j.
4. *Amplitude.* |∇ρ|²/(4u³) ≤ ρP/u³, and ρ/u² ≤ 1, so ∇²u ≥ −k²ρ/u ≥ −k²u. Correct.
5. *Spherical mean.* The mean of ∇²u is (rw)''/r, with g(0) = 0 and g'(0) = u(x₀). Correct.
6. *Sturm.* (g'h − gh')' = h(g'' + k²g) ≥ 0, and the bracket vanishes at 0. So g/h is nondecreasing with limit u(x₀)/k. Correct.
7. *Jensen and δ → 0.* Correct.
8. *Bound case.* ε_max < 0 gives k² = 2m² sup|Φ|/ħ². Correct once ε_max < 0 is given.
9. *Corollary.* sin s/s = 1/√2 at s = 1.3916, and ħ/m = 19.17 kpc km/s at 1e-22 eV. This gives 17.4 and 3.83 pc, then 24.2 and 5.33 pc. Correct.

**Minor gaps (none changes the bound in ordinary cases)**

- Hölder Φ on the *closed* ball gives C² modes only in the *open* ball by interior regularity. Nothing is assumed about Φ just outside, so "twice continuously differentiable there" is not justified at r = R. The fix is to prove the claim for r < R and take r → R by continuity of ρ.
- "Bound" and "Φ → 0" are said to imply ε_max < 0. If bound only means normalizable, this is false for general decaying potentials (von Neumann–Wigner embedded eigenvalues). It should be a definition, or be derived from Poisson's equation with a decay condition.

**Dimensions and limits.** kr is dimensionless. The range shrinks to zero as ħ/m → 0. The constant-Φ s-wave mode saturates the claim. That does not show the escape-speed form or the constant 1.39 is sharp for a self-gravitating system.

**Use of hypothesis.** Used, and not secretly strengthened. These extra assumptions are separate from the hypothesis and are disclosed:
- static Φ
- finitely many discrete modes
- infinite-time average
- Hölder regularity
- isolation and boundness

Static Φ is a severe restriction: for a self-gravitating multimode halo it is only approximate, with no error estimate. The "restricts off-center persistent clumps" remark therefore excludes a self-bound moving clump, whose potential is not static.

**Triviality.** Not a restatement. It is close to a textbook consequence, since a Hoffmann-Ostenhof-type inequality plus Helmholtz/Sturm comparison gives r ≳ ħ/(m v_esc) with an explicit constant.

**Consistency with existing bounds.** A one-sided 24 pc minimum at 2.2e-21 eV does not conflict with the Leo II bound (m > 2.2e-21 eV).

**What I searched.** Core-radius and density-gradient bounds from uncertainty; eigenmode and time-averaged halo density bounds; Hoffmann-Ostenhof and spherical-mean sin(kr)/(kr) subsolution bounds; clump-size bounds; ground-state Schrödinger–Poisson constants. I did not find the spherical-mean bound or the 1.39 ħ/(m v_esc) corollary. The search was limited. For arXiv:2604.04784 I could read only the abstract and search excerpts.

**Closest prior work**
- [Hui, Ostriker, Tremaine, Witten](https://arxiv.org/abs/1610.08297) ([full text read](https://ar5iv.labs.arxiv.org/html/1610.08297)): central-density and half-mass-radius bounds for fixed M and m, and ground-state constants.
- [Davies & Mocz](https://ar5iv.labs.arxiv.org/html/1908.04790): γ̂ = 0.6495 in the V(0) = 0 convention.
- [Zimmermann et al.](https://arxiv.org/abs/2502.12030): Leo II bound using stationary wavefunctions.
- [Uncertainty relations for Madelung variables](https://arxiv.org/abs/2604.04784): minimum core radius from uncertainty plus hydrostatic equilibrium, a different result.
- [Self-consistent virialized wave halos](https://arxiv.org/pdf/1801.02320): title suggests related halo construction; seen only as a search result.
- [Mathematical physics lecture notes](https://arxiv.org/pdf/1805.03063): Hoffmann-Ostenhof inequality.
- [Electron densities for atoms](https://arxiv.org/pdf/math/0005018): subsolution estimates for electron densities.
