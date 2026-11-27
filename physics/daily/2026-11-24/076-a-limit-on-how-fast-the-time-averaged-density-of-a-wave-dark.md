# A limit on how fast the time-averaged density of a wave dark matter halo can fall around any point, in a static potential

- Hypothesis: #76 Dark matter is a galaxy-sized quantum wave ([file](../../hypotheses/076-dark-matter-is-a-galaxy-sized-quantum-wave.md))
- Date: 2026-11-24
- Status: NOT LEAN-PROVEN (prose only, AI-checked before Lean was required); not reviewed by a human
- Novelty: no prior work found in one AI web search, which does not prove it is new

## Hypothesis assumed
Dark matter is one free, nonrelativistic boson species of mass m (about 1e-22 to 1e-20 eV) described by a classical complex wave ψ with mass density |ψ|², obeying

iħ ∂ψ/∂t = −(ħ²/2m) ∇²ψ + mΦψ.

Φ is the total gravitational potential per unit mass, including dark matter, stars and gas. "Free" means no non-gravitational interaction. This is the precise formulation used.

## Result
**Regime.** Φ is static. ψ is a superposition of finitely many discrete (square-integrable) energy modes of any angular momentum, with arbitrary amplitudes and phases. Let ε_max be the largest specific energy of any populated mode (mode energy divided by m). Let ρ(x) be the infinite-time average of |ψ|². No spatial symmetry is assumed.

**Claim.** Take any point x₀ and radius R such that Φ is Hölder continuous on an open neighborhood of the closed ball of radius R about x₀. Choose any k > 0 satisfying

k² ≥ (2m²/ħ²) sup over the ball of [ε_max − Φ].

Then ⟨ρ⟩_r, the average of ρ over the sphere of radius r about x₀, obeys

**⟨ρ⟩_r ≥ ρ(x₀) [ sin(kr)/(kr) ]², for 0 < r ≤ R and kr ≤ π.**

**Escape-speed form.** Suppose also that Φ ≤ 0, Φ → 0 at infinity, Φ is not identically zero on the ball, and ε_max < 0. Then k = m v_esc/ħ is allowed, where v_esc = (2 sup|Φ|)^½ over the ball is the largest escape speed there.

**Corollary (half-density radius).** Under the escape-speed assumptions, let ρ(x₀) > 0 and let r_½ be any radius with ⟨ρ⟩_r ≤ ρ(x₀)/2 at r = r_½. Let the regularity condition hold for the ball of radius r_½, and let v_esc be the largest escape speed in that ball. Then

r_½ ≥ 1.39 ħ/(m v_esc).

For an illustrative v_esc = 50 km/s this gives r_½ ≥ 24 pc at m = 2.2e-21 eV, and r_½ ≥ 5.3 pc at m = 1e-20 eV.

## Why it matters
Within the stated regime, the bound does not assume that the halo is a ground-state soliton, spherical, or dominated by dark matter. It covers excited and multimode states, and potentials partly made by baryons. It applies about every point, so it also limits off-center peaks of the time-averaged density. It uses an escape speed in place of a fitted core profile.

## Logic
1. **Time average.** Group modes of equal energy into one function ψ_j, with Hψ_j = mε_jψ_j and distinct ε_j, where H = −(ħ²/2m)∇² + mΦ. A combination of degenerate modes is again an eigenfunction. Then ψ = Σ_j ψ_j exp(−imε_jt/ħ). The finitely many cross terms oscillate at nonzero frequencies and average to zero, so ρ = Σ_j |ψ_j|².

2. **Laplacian of ρ.** By elliptic regularity each ψ_j is twice continuously differentiable on a neighborhood of the closed ball. There ∇²ψ_j = (2m²/ħ²)(Φ − ε_j)ψ_j. Set P = Σ_j |∇ψ_j|². Then, on the ball,
   ½∇²ρ = P + (2m²/ħ²) Σ_j (Φ − ε_j)|ψ_j|² ≥ P − k²ρ,
   because ε_j − Φ ≤ ε_max − Φ ≤ ħ²k²/(2m²).

3. **Gradient bound.** Since ∇ρ = 2 Re Σ_j ψ_j* ∇ψ_j, Cauchy-Schwarz gives |∇ρ|² ≤ 4ρP.

4. **Inequality for the amplitude.** Let u = (ρ + δ²)^½ with constant δ > 0. This is twice continuously differentiable even at zeros of ρ. Then
   ∇²u = ∇²ρ/(2u) − |∇ρ|²/(4u³) ≥ (1/u)[P − k²ρ − Pρ/u²] ≥ −k²ρ/u ≥ −k²u.
   The last two steps use ρ ≤ u².

5. **Spherical mean.** Let w(r) be the mean of u over the sphere of radius r about x₀. The spherical mean of ∇²u is (1/r)(rw)''. With g = rw, for 0 < r ≤ R,
   g'' + k²g ≥ 0, g(0) = 0, g'(0) = u(x₀).

6. **Sturm comparison.** Let h = sin(kr), so h'' = −k²h and h ≥ 0 for kr ≤ π. Then (g'h − gh')' = h(g'' + k²g) ≥ 0. The bracket vanishes at r = 0, so it is nonnegative, and g/h is nondecreasing for 0 < kr < π. As r → 0, g/h → u(x₀)/k. Hence w(r) ≥ u(x₀) sin(kr)/(kr). At kr = π the right side is zero and the inequality is trivial.

7. **Return to density.** By Jensen, w² ≤ ⟨u²⟩_r = ⟨ρ⟩_r + δ². Both sides of the inequality in step 6 are nonnegative, so ⟨ρ⟩_r + δ² ≥ [ρ(x₀) + δ²][sin(kr)/(kr)]². Letting δ → 0 gives the claim.

8. **Escape-speed form.** If ε_max < 0 and Φ ≤ 0, then ε_max − Φ < |Φ| at each point. So k² = 2m² sup|Φ|/ħ² = (m v_esc/ħ)² is allowed, and it is positive.

9. **Corollary.** The function sin(s)/s decreases on (0, π) and equals 1/√2 at s = 1.3916 to four decimals. If k r_½ < 1.39, the claim would give ⟨ρ⟩ > ρ(x₀)/2 at r_½, a contradiction. Numerically ħ/m = 19.17 kpc km/s × (1e-22 eV/m). Division by 50 km/s gives 17.4 pc and 3.83 pc for the two masses. Multiplying by 1.39 gives 24.2 pc and 5.33 pc, rounded down above.

10. **Checks.**
    - *Dimensions:* ħ/m is length²/time, so m v/ħ is an inverse length and kr is dimensionless.
    - *Saturation:* in a ball of constant Φ, take a single s-wave mode with ψ ∝ sin(kr)/r and k² = 2m²(ε − Φ)/ħ² > 0. The claim is then an equality about the center. This shows that the ε_max form is sharp. It does not show that the escape-speed form or the number 1.39 is sharp for a self-gravitating halo.
    - *Smooth potential, exact:* let Φ = ½ω²r² with the ground state ε = 3ħω/(2m). About the center, k² = 3mω/ħ and ρ/ρ(0) = exp(−mωr²/ħ) = exp(−k²r²/3). The claim requires exp(−s²/6) ≥ sin(s)/s for 0 < s ≤ π. This is true: from sin(s)/s = Π_n(1 − s²/(n²π²)) and 1 − x ≤ e^(−x), one has sin(s)/s ≤ exp(−s² Σ_n 1/(n²π²)) = exp(−s²/6). The half-density radius obeys k r_½ = (3 ln 2)^½ = 1.44 > 1.39.
    - *Particle limit:* as ħ/m → 0, k → ∞ and the range r ≤ π/k shrinks to zero. No restriction survives.
    - *Existing bound:* the quoted dwarf constraint is m above about 2.2e-21 eV, and the two masses used are at or above it. The corollary is only a lower limit on a length, tens of parsecs or less here. It requires no larger core, so it does not conflict with that constraint.

## Where the hypothesis is used
- Step 1 uses a wave with discrete modes, whose time-averaged density is a sum of |ψ_j|².
- Step 2 uses the wave equation to tie the curvature of ρ to m²/ħ². Collisionless particles have no such relation. For example, particles on nearly circular orbits of all orientations in a fixed smooth spherical potential can form an arbitrarily thin static shell. About a point on that shell, the spherical mean density falls to half within an arbitrarily short distance. The result therefore fails for particle dark matter.
- A single mass m and the absence of other interactions fix k. The mass range gives the parsec-scale numbers.

## Extra inputs
- Nonrelativistic classical-field (Schrödinger) description with density |ψ|²: standard, included in the formulation above.
- Static Φ: assumed. It is exact for a single self-consistent stationary state or an externally fixed potential, and approximate for a multimode halo whose fluctuations source Φ.
- Finitely many populated discrete modes: assumed.
- Infinite-time average as the definition of ρ: assumed. Instantaneous interference granules are not covered.
- Φ Hölder continuous on an open neighborhood of the closed ball: assumed. A point mass inside the ball is excluded.
- Interior elliptic regularity, giving twice continuously differentiable modes there: standard theorem.
- Φ ≤ 0, Φ → 0 at infinity and ε_max < 0, for the escape-speed form only: assumed. The condition ε_max < 0 is imposed directly and is not inferred from normalizability. Where it fails, or in an external field, only the ε_max form applies.
- Cauchy-Schwarz, Jensen, Sturm comparison, the spherical-mean identity and the product formula for sin: standard mathematics. Steps 2 to 4 are the analogue of the known Hoffmann-Ostenhof type inequality for the square root of an electron density: standard.
- Values of ħ, c and the parsec: standard.
- v_esc = 50 km/s: assumed illustrative value, not a measurement.

## Weakest step
The static potential used in step 1. In a real multimode halo, granules and core oscillations make Φ time dependent. The modes are then not exactly stationary, and correlations between fluctuations of Φ and |ψ|² are missing. No error estimate is derived, and the effect may be of order one where a self-gravitating core oscillates strongly. The claim is restricted to static Φ for this reason. In particular it does not cover a moving self-bound clump. A finite observation time also leaves residual interference, so use with data needs a separate estimate of averaging. The mathematical ingredients are standard; what is offered as new is their combination into this bound for wave dark matter. I made no literature search of my own.

## Check report (separate AI call)
VERDICT: VALID
NOVELTY: NOT FOUND
NOTES:
This review checks a derivation, not a proof. I recomputed everything by hand and ran no numerical code.

**Derivation as re-done**
1. **Time average: correct.** Grouping degenerate modes leaves finitely many cross terms at nonzero frequencies (ε_j−ε_l)m/ħ. These average to zero, so ρ = Σ|ψ_j|².
2. **Laplacian: correct.** From Hψ_j = mε_jψ_j, ∇²ψ_j = (2m²/ħ²)(Φ−ε_j)ψ_j. Then ½∇²ρ = Σ(|∇ψ_j|² + Re ψ_j*∇²ψ_j) = P + (2m²/ħ²)Σ(Φ−ε_j)|ψ_j|² ≥ P − k²ρ.
   - With Φ locally Hölder, interior Schauder regularity gives C^{2,α} modes near the closed ball. The standard theorem applies as used.
   - sup Φ and inf Φ are finite on the compact ball, so a finite k exists.
3. **Gradient bound: correct.** |∇ρ| ≤ 2Σ|ψ_j||∇ψ_j| ≤ 2√(ρP).
4. **Amplitude inequality: correct.** u = √(ρ+δ²) is C², including at nodes. ∇²u = ∇²ρ/(2u) − |∇ρ|²/(4u³) ≥ [P(1−ρ/u²) − k²ρ]/u ≥ −k²u. The signs hold because P ≥ 0 and ρ ≤ u².
5. **Spherical mean: correct.** The mean of ∇²u is (rw)''/r, so g = rw gives g'' + k²g ≥ 0, with g(0) = 0 and g'(0) = u(x₀). The radius condition r ≤ R is respected.
6. **Sturm comparison: correct.** (g'h−gh')' = h(g''+k²g) ≥ 0 on (0, π/k]. The bracket starts at 0, and g/h → u(x₀)/k. Hence w ≥ u(x₀) sin(kr)/(kr).
7. **Return to density: correct.** Jensen goes in the right direction (w² ≤ ⟨u²⟩). Squaring is legitimate because sin(kr) ≥ 0 for kr ≤ π. The limit δ → 0 is harmless.
8. **Escape-speed form: correct.** ε_max < 0 and Φ ≤ 0 give ε_max−Φ < |Φ|, so k = m v_esc/ħ is allowed. It is positive and finite.
9. **Corollary: correct.** sin(1.39)/1.39 = 0.7077 > 0.70711, so kr_½ < 1.39 contradicts the half-density condition. The ball used for v_esc is the ball of radius r_½, so there is no domain mismatch. The numbers check:
   - The root of sin(s)/s = 1/√2 is 1.3916.
   - ħ/m = 19.17 kpc km/s at 1e-22 eV.
   - At 2.2e-21 eV: 17.43 pc × 1.39 = 24.2 pc.
   - At 1e-20 eV: 3.83 pc × 1.39 = 5.33 pc.
10. **Checks**
    - **Dimensions:** correct.
    - **Saturation:** exact for constant Φ.
    - **Harmonic case:** k² = 3mω/ħ and ρ/ρ(0) = exp(−k²r²/3). The product bound is correct, and √(3 ln 2) = 1.442 > 1.39.
    - **Particle limit:** correct in conclusion, but loosely worded. If ε_max < Φ throughout the ball, k need not diverge. The surviving statement is ⟨ρ⟩ ≥ ρ(x₀) in a forbidden region, where a particle density vanishes, so it restricts nothing. This does not affect the claim.
    - **Existing bounds:** a lower limit on a length of 5–24 pc does not conflict with the quoted m > 2.2e-21 eV.

**Use of the hypothesis:** The wave equation is essential. The thin-shell counterexample is valid: a shell of thickness δ has spherical mean about δ/(2r) times the peak for r ≫ δ, so the analogue fails for collisionless particles. The hypothesis is not strengthened silently. "Free", one species, and the nonrelativistic classical field are declared as the formulation. The sup over ε_j and the use of P make this more than a restatement.

**Extra assumptions, all separate from the hypothesis and all declared**
- Static Φ. For multimode self-gravitating halos this is an approximation with no error estimate.
- Finitely many square-integrable modes.
- Infinite-time averaging.
- Local Hölder continuity, so no point mass inside the ball.
- For the escape-speed form only: Φ ≤ 0, Φ → 0 at infinity, and ε_max < 0.
- The illustrative v_esc = 50 km/s.

**Limits on physical strength, not errors:** The bound is conservative. It does not cover instantaneous granules, oscillating cores or moving clumps, as stated. It constrains sphere averages, not every direction.

**Literature search:** I searched for fuzzy-dark-matter core-radius bounds from mode superpositions, Hoffmann-Ostenhof inequalities applied to wave dark matter, sin(kr)/(kr) spherical-mean bounds, escape-speed band-limit bounds, and the Leo II eigenmode limit. I found neither the combined bound nor the half-density corollary. The ingredients are known. I worked mostly from abstracts and search summaries: the full text of 2405.20374 was not readable, and the Phys. Rev. A page did not load. NOT FOUND is therefore limited to that coverage.

Closest prior work:
- Differential inequality for √ρ (Hoffmann-Ostenhof type, 1977), the source of steps 2–4 in the electron-density setting: https://link.aps.org/doi/10.1103/PhysRevA.16.1782
- Froese and Herbst, lower bounds on spherical averages of Schrödinger solutions (title seen only, different kind of bound): https://portal.mardi4nfdi.de/wiki/Publication:761632
- Positivity and decay lower bounds for the spherically averaged atomic density: https://www.arxiv.org/pdf/math-ph/0608022
- Zimmermann et al., Leo II wave-function ensemble, m > 2.2e-21 eV: https://arxiv.org/abs/2405.20374
- Benito et al., the hypothesis source, m > 2.2e-21 eV at 2σ: https://arxiv.org/abs/2502.12030
- Minimum core radius from Madelung uncertainty plus hydrostatic equilibrium, a different method with r_c ∝ m^(-1/2): https://arxiv.org/abs/2604.04784
- Analytical core-halo bounds (Langer's method, specific halo profile): https://arxiv.org/abs/2208.06562
- Segue 1/2 heating limit, about 3e-19 eV. It is stronger than the masses used, but the hypothesis fixes the range: https://arxiv.org/abs/2203.05750

## 9pm verification (separate agent)
VERDICT: VALID
NOVELTY: NOT FOUND
NOTES:

I rederived the result independently by hand. No numerical code was run. I found no broken step and no counterexample.

**Step findings**

1. **Time average.** The energies are distinct and finite in number, so every cross term has a nonzero frequency and averages to zero pointwise. Grouping degenerate modes is legitimate because a finite combination is again an eigenfunction. Hence ρ = Σ|ψ_j|². Holds.

2. **Laplacian.** −(ħ²/2m)∇²ψ + mΦψ = mεψ gives ∇²ψ = (2m²/ħ²)(Φ − ε)ψ. With real Φ, ½∇²ρ = P + (2m²/ħ²)Σ(Φ − ε_j)|ψ_j|². The choice of k bounds this below by P − k²ρ. A locally Hölder Φ and an L² distributional solution give ψ_j in C^{2,α} locally, by standard interior Schauder regularity. The neighborhood of the closed ball covers r = R. Singularities of Φ outside the neighborhood do no harm. Holds.

3. **Gradient bound.** |∇ρ| ≤ 2Σ|ψ_j||∇ψ_j| ≤ 2(ρP)^½. This is valid for complex gradients. Holds.

4. **Amplitude inequality.** From u∇²u + |∇u|² = ½∇²ρ, ∇²u = ∇²ρ/(2u) − |∇ρ|²/(4u³) ≥ (1/u)[P(1 − ρ/u²) − k²ρ] ≥ −k²ρ/u ≥ −k²u. The δ regularization handles nodes of ρ. Holds.

5. **Spherical mean.** The mean of ∇²u is (rw)''/r. So g'' + k²g = r⟨∇²u + k²u⟩ ≥ 0, with g(0) = 0 and g'(0) = u(x₀). Holds.

6. **Sturm comparison.** (g'h − gh')' = h(g'' + k²g) ≥ 0 while h ≥ 0, and the bracket vanishes at 0. So g/h is nondecreasing on 0 < kr < π with limit u(x₀)/k. The endpoint kr = π is trivial. Holds. If ε_max − Φ ≤ 0 throughout the ball, any k > 0 works and the claim is merely weak.

7. **Return to density.** Jensen applies, both sides are nonnegative so squaring is safe, and the limit δ → 0 holds. The case ρ(x₀) = 0 is trivial.

8. **Escape-speed form.** ε_max − Φ < −Φ = |Φ| pointwise, so k² = 2m² sup|Φ|/ħ² = (m v_esc/ħ)². It is positive because Φ is not identically zero on the ball, and finite because Φ is continuous on a compact set. Holds.

9. **Corollary.**
   - sin(s)/s = 1/√2 at s = 1.39156. For k r_½ < 1.39, the claim gives ⟨ρ⟩ > ρ(x₀)/2, a contradiction.
   - v_esc is defined on the same ball, so there is no quantifier mismatch.
   - ħ/m: 6.582e-16 eV s × (2.998e5 km/s)² / 1e-22 eV = 5.916e17 km²/s = 19.17 kpc km/s.
   - This gives 17.43 pc and 3.834 pc, times 1.39 = 24.2 pc and 5.33 pc. The quoted 24 pc and 5.3 pc are rounded down, the safe direction.

10. **Checks.**
    - *Dimensions:* correct.
    - *Constant Φ, s-wave:* ρ ∝ [sin(kr)/r]² gives equality at the center. It can be realized inside a finite well.
    - *Harmonic ground state:* k² = 3mω/ħ and ρ/ρ(0) = exp(−k²r²/3). The product-formula argument is valid on (0, π], where all factors are nonnegative, and Σ1/(n²π²) = 1/6. (3 ln 2)^½ = 1.442.
    - *Particle limit:* the bound disappears, as stated.
    - *Existing bound:* a parsec-scale lower limit on a length does not conflict with m above about 2.2e-21 eV.
    - *Thin-shell example:* circular orbits with isotropic orientation and radii spread over a width t give a static shell of finite density. The mean over a sphere of radius r ≫ t about a shell point is of order t/r times the central value. So the particle contrast is correct.

**Attempts at a counterexample**
- Nodes of ρ and degenerate complex modes: no failure (δ regularization; sums of |ψ_j|²).
- Off-center points: the argument uses no symmetry.
- Finite wells with ε_max close to 0: consistent.
- A Coulomb point mass would break regularity inside the ball, but it is explicitly excluded.
- ε_max ≥ 0 or a nonzero Φ at infinity would break only the escape-speed form, and these are excluded.

**Hypothesis check.** The added restrictions are listed separately: classical Schrödinger field, static Φ, finitely many discrete modes, infinite-time average, Hölder Φ, and ε_max < 0. The nonlinear Schrödinger–Poisson multimode case is not claimed. The mass range enters only the numbers. I see no undisclosed strengthening. The limited scope (static Φ) is a real physical limitation, but it is stated.

**Novelty search.** I searched for Hoffmann-Ostenhof type bounds applied to fuzzy dark matter, density-gradient and half-density limits from eigenmodes or escape speed, Schrödinger inequalities for the root density, and the dwarf mass bound. I did not read every result in full. The ingredients are known, but I did not find this spherical-mean lower bound, or its escape-speed corollary, stated for wave dark matter.

Related work:
- [Zimmermann et al., Dwarf galaxies imply dark matter is heavier than 2.2e-21 eV](https://www.arxiv.org/pdf/2405.20374): wavefunction reconstruction for Leo II. It is the source of the mass limit and uses a different method.
- [Yavetz, Li and Hui, Construction of Wave Dark Matter Halos](https://arxiv.org/pdf/2109.06125): eigenmode superposition in a static potential. The search summary reports cored centers as universal, and I saw no such inequality.
- [Analytical approach to core-halo structure of fuzzy dark matter](https://arxiv.org/html/2208.06562.pdf): bounds on soliton core radius and mass for a specific halo model.
- [Multifield Ultralight Dark Matter](https://arxiv.org/pdf/2301.07114): eigenmode sum truncated in energy.
- ["Schrödinger inequalities" and asymptotic behavior of the electron density](https://scilit.net/publications/200d545343179c05f07e6ea60b555dc8): the known analogue of steps 2 to 4 for electron densities.
- [Positivity and lower bounds to the decay of the atomic one-electron density](https://www.arxiv.org/pdf/math-ph/0608022): lower bounds on spherically averaged atomic densities, a different setting and form.
