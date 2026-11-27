# Conservation law for the Hawking-star census: a seed-independent accretion-luminosity function and its parameter-free mean

- Hypothesis: #46 Some stars have black holes in their cores ([file](../../hypotheses/046-some-stars-have-black-holes-in-their-cores.md))
- Date: 2026-11-24
- Status: REJECTED by the AI check
- Novelty: see check

## Hypothesis assumed
Precise formulation: some main-sequence stars captured a primordial black hole (PBH) at birth. The hole sits at the center, grows by accretion, and adds a power L to the star's energy budget while its mass M is much less than the stellar mass. Such stars form a population with holes at different stages of growth. The PBH abundance, seed mass function and capture probability are left free.

## Result
Let x = ln L, and let n(x) dx be the number of Hawking stars in a galaxy with accretion power in dx. Consider a window L1 < L < L2, with all seeds starting below L1. Define Λ = ln(L2/L1) and the growth time τ(x) = L/(dL/dt), and let R be the rate at which stars cross the window.

1. **Census law.** For a steady crossing rate, no loss of hosts inside the window, and a common τ(x),

   n(x) = R τ(x).

   The seed mass function, abundance and capture probability enter only through the constant R, so the shape of n measures the accretion law. If L ∝ M^p with p > 0 and constant radiative efficiency η, then n ∝ L^(-(p-1)/p).

2. **Parameter-free test.** For Eddington-type growth (p = 1, constant λ/κ and η), n is flat in ln L and

   mean(L) = (L2 - L1)/Λ.

   This contains no λ, κ, η or PBH property. It also holds for a mixture of host classes with different λ, κ and η, if each is constant in the window. For a one-decade window:
   - Eddington-type (p = 1): mean(L) = 3.91 L1.
   - Bondi-type with constant η (p = 2): mean(L) = √10 L1 = 3.16 L1.

3. **Power identity.** For any accretion law with constant η, in a steady state without host loss, for a window with mass limits M1, M2 common to all hosts and total accretion power ΣL,

   R = (1 - η) ΣL / [η c² (M2 - M1)].

4. **Drift and host loss.** If the entry rate at L1 varies as exp(kt), hosts are lost at constant rate γ, and τ is constant, then

   n ∝ exp[-s(x - x1)], with s = (k + γ)τ.

## Why it matters
Predicted Hawking-star abundances depend on an unknown PBH mass function and capture rate. Results 1 and 2 predict the shape of the population even when its size is unknown. With perfect L values, the flat law has a standard deviation of 2.49 L1 over a decade, so about 100 stars would separate the two accretion laws at about 3σ.

Result 3 is the Hawking-star analogue of the Soltan argument for quasars. It gives the rate at which holes pass M2. That rate bounds from above the steady rate at which holes that traverse the window go on to consume their hosts, since some hosts may die first. I have not seen these results stated for Hawking stars, but I have made no exhaustive search.

## Logic
1. **Growth.** With η the radiated power divided by the rest-mass inflow rate times c², dM/dt = (1 - η)L/(ηc²). Dimensions: (erg/s)/(erg/g) = g/s. If L rises with M, each star moves monotonically to larger x at speed dx/dt = 1/τ(x).

2. **Continuity.** No Hawking star enters the population inside the window, since all seeds start below L1. Counting stars gives

   ∂n/∂t + ∂(n/τ)/∂x = -γn.

   The flux n/τ is the number of stars crossing x per unit time.

3. **Result 1.** With ∂n/∂t = 0 and γ = 0, the flux is constant, so n = Rτ. For L ∝ M^p, τ = M/(p dM/dt) ∝ M/L ∝ L^((1-p)/p).

4. **Result 2.** For p = 1, L = λ4πGMc/κ gives τ = ηκc/[4πGλ(1 - η)], independent of x. Then N = RτΛ and ΣL = Rτ(L2 - L1), whose ratio is the stated mean. For classes j in the same L window, n = Σ_j R_j τ_j is still flat. For p = 2, n ∝ L^(-1/2), so

   mean(L) = ∫L^(1/2)dx / ∫L^(-1/2)dx = √(L1 L2).

5. **Result 3.** The flux in M is also R, so the number per unit mass is R/(dM/dt). Hence ΣL = R∫L dM/(dM/dt) = Rηc²(M2 - M1)/(1 - η). The growth law cancels.

6. **Result 4.** Insert n = exp(kt)f(x) into step 2 with constant τ: f'/τ = -(k + γ)f. This gives the stated slope.

7. **Sensitivity to varying τ.** If τ(x) stays between (1 - ε)τ0 and (1 + ε)τ0, then n is flat within the same factors, and the mean stays within a factor (1 + ε)/(1 - ε) of Result 2, up or down. The law n = Rτ(x) needs no constancy.

8. **Numbers.** Take κ = 1.4 cm² g⁻¹, η = 0.08, λ = 1.
   - 4πGc/κ = 1.8 × 10⁴ erg s⁻¹ g⁻¹ and τ = 1.4 × 10⁸ yr. Crossing a decade takes 3.2 × 10⁸ yr.
   - For L from 0.01 to 0.1 solar luminosities, M1 ≈ 1.1 × 10⁻⁶ and M2 ≈ 1.1 × 10⁻⁵ solar masses.
   - If |k + γ| ≤ 0.3 Gyr⁻¹, then |s| ≤ 0.04, and the mean of 3.91 L1 shifts by at most about 0.07 L1.
   - Consistency check: N = 10⁵ stars gives R = N/(τΛ) ≈ 3.1 × 10⁻⁴ yr⁻¹. Independently, ΣL ≈ 3.9 × 10³ solar luminosities in Result 3 gives R ≈ 3.2 × 10⁻⁴ yr⁻¹, equal within rounding.

9. **Limiting cases.**
   - s → 0 in Result 4 recovers the flat law.
   - R → 0 gives no Hawking stars.
   - L2 → L1 gives mean(L) → L1 for either law.
   - λ → 0 at fixed R makes τ diverge. The census then cannot be steady over the age of the galaxy, so Results 1 to 3 do not apply.

10. **Existing bounds.** Seeds below 10⁻⁶ solar masses include the asteroid-mass range, where PBH limits are weakest. The result sets no abundance. The illustrative ΣL is about 10⁻⁷ of a galactic luminosity of a few × 10¹⁰ solar luminosities. Nothing requires a hole in the Sun.

## Where the hypothesis is used
- Capture of seeds at star birth supplies the entry flux and the absence of sources in the window (step 2).
- Growth of the hole by accretion supplies the motion in x (step 1). An inert hole has no motion and no census law.
- Accretion power in otherwise ordinary stars supplies L, the quantity whose distribution is predicted.

## Extra inputs
- Number conservation along deterministic trajectories: standard.
- Energy accounting for accretion with efficiency η: standard.
- Eddington-type (p = 1) or Bondi-type (p = 2) scaling, with fixed central conditions: assumed, only where stated.
- All seeds start below L1: assumed.
- Steady entry rate over one crossing time and negligible host loss: assumed. Result 4 gives the correction for exponential drift and constant loss.
- Constant η (Results 2 and 3, and the power laws): assumed.
- L grows smoothly and monotonically, with rapid variability averaged out: assumed.
- Sample selection independent of L within the window, with L measurable: assumed for the observational test.
- Numerical values of κ, η, λ, N and galactic luminosity: assumed, for illustration only.

## Weakest step
The observational step is weakest. L must be separated from fusion power star by star, or inferred from Hawking-star models, and selection must not depend on L. No existing sample does this. Errors in L that vary across the window would mimic a change of p.

On the theory side, the flat law needs constant τ. The star's center readjusts as L grows, so κ and λ may drift across a decade and τ(x) would need stellar models. Step 7 bounds the effect for a given drift, but I have not computed that drift. Host loss also depends on age and need not have constant γ. A drift in τ, or in the entry rate, could be confused with a different accretion law. The conservation law n = Rτ(x) does not depend on constant τ.

## Check report (separate AI call)
VERDICT: INVALID
NOVELTY: NOT FOUND
NOTES:

Most of the algebra and numbers are correct. I fail it on an under-specified Result 3, a consistency check wrongly called independent, and a misattributed use of the hypothesis. The "parameter-free" claim also has limited content.

**Re-derivation (a derivation, not a proof)**
- **Growth and continuity:** Let ẋ = 1/τ. With no sources in the window, ∂n/∂t + ∂(n/τ)/∂x = −γn. With ∂n/∂t = 0 and γ = 0, n = Rτ.
- **Power law:** For L ∝ M^p, dM/dt ∝ L at constant η, so τ = M/(p dM/dt) ∝ L^((1−p)/p). Correct.
- **p = 1:** n is flat and mean(L) = (L2−L1)/Λ. Correct.
- **p = 2:** n ∝ L^(−1/2), so mean(L) = √(L1L2). Correct.
- **Mixtures in Result 2:** R_jτ_j is flat for each class, so the sum is flat. This is correct if every class is separately steady and its seeds start below the common L1.
- **Result 4:** Separable, with f'/f = −(k+γ)τ. Correct.
- **Step 7:** The bound (1+ε)/(1−ε) is correct for a ratio of positively weighted integrals.
- **Dimensions and limits:** Both are fine. s → 0 recovers the flat law, and L2 → L1 gives mean → L1.

**Numbers checked**
- 4πGc/κ = 1.80×10⁴ erg s⁻¹ g⁻¹, τ = 1.38×10⁸ yr, and one decade takes 3.18×10⁸ yr.
- M1 = 1.07×10⁻⁶ solar masses.
- Mean = 3.909 L1 and SD = 2.494 L1. For 100 stars, 0.747/0.249 ≈ 3.0σ.
- Covariance of L and x = 1.59 L1. Times s = 0.041 this gives 0.066 L1, as stated.

**Errors and gaps**
1. **Result 3 (step 5) is false for a host mixture unless η is common.**
   - It is stated for "any accretion law with constant η" and "mass limits common to all hosts", which is population language. Result 2 uses "constant" for classes that have different η.
   - Step 5 silently uses one growth law. The correct sum is ΣL = c²(M2−M1) Σ_j R_j η_j/(1−η_j). Different λ and κ cancel, but different η do not.
   - Counterexample: equal R_j with η = 0.06 and 0.30 gives a mean η/(1−η) of 0.246. Inserting η = 0.08 (factor 0.087) overestimates R by 2.8. Inserting the mean η = 0.18 (factor 0.220) overestimates it by 12%.
   - The formula needs "same η for all hosts", or a crossing-rate-weighted mean of η/(1−η). Neither is stated. "Constant η" in Extra inputs does not settle it, because it also covers Result 2, where η may vary by class.

2. **The step 8 check is not independent.**
   - ΣL ≈ 3.9×10³ solar luminosities is just N × 3.91 L1, taken from the same flat law and the same N, η and κ. Result 3 then returns N/(τΛ) identically.
   - Unrounded, both routes give 3.15×10⁻⁴ yr⁻¹. The quoted 3.1 versus 3.2 is only rounding. "Independently" is wrong, and the check tests arithmetic, not physics.

3. **An extra assumption is credited to the hypothesis.**
   - "Where the hypothesis is used" says capture at birth supplies the absence of sources in the window. It does not: a star can capture a seed heavier than M1 at birth and enter inside the window.
   - The absence of sources comes from "all seeds start below L1", listed elsewhere as an extra assumption. The two sections conflict.

4. **"Parameter-free" and "seed-independent" hold only inside an assumed steady state.**
   - The correction s = (k+γ)τ depends on λ, κ and η through τ, and k depends on the seed mass function through the delay from seed to L1.
   - At the same |k+γ| = 0.3 Gyr⁻¹, λ = 0.1 gives s ≈ 0.41, close to the s = 1/2 that exactly mimics p = 2. Bellinger et al. discuss a Flammang limit of about 10⁻³ L_E. There τ ~ 10² Gyr and no steady state exists.
   - The submission mentions slow growth as λ → 0 but quotes the small shift only for λ = 1. The 3σ separation is therefore conditional on λ near 1. It concedes that drift can be confused with the accretion law, but not how close this is for moderate λ.

5. **Contact with existing models and bounds is thin.**
   - The literature puts the Bondi–Eddington transition near 2×10⁻¹⁰ solar masses and 10⁻⁵ solar luminosities, far below the illustrated 0.01–0.1 solar luminosity window. The p = 2 alternative there needs an uncapped accretion model, which is not said.
   - A 10⁻¹¹ solar mass seed reaches the transition only near 5 Gyr in those models. Much of the asteroid-mass range may never reach the window, so step 10's reference to that range is too loose.
   - N = 10⁵ (R ≈ 3×10⁻⁴ yr⁻¹) is not compared with star formation times any capture probability.
   - Constant η is assumed, although arXiv:2312.07647 already models adaptive efficiency with photon trapping.

6. **Triviality.** Results 1 and 4 are the one-dimensional continuity equation. Result 2 is the mean of a log-flat distribution. Result 3 is the Soltan bookkeeping the author names. Hawking-star physics enters only by labelling L and supplying an entry flux, so the same formulas hold for any exponentially growing source. The application is legitimate but thin.

**Extra assumptions beyond the hypothesis**
Steady entry; negligible or exponential host loss; seeds below L1 for every class; monotonic L(M); constant η (and, unstated, common η in Result 3); fixed central conditions; p = 1 or 2; λ = 1 for the illustrated shift; L measurable without L-dependent selection.

**Searches**
I searched for Hawking-star population luminosity functions and continuity equations; the Soltan argument applied to PBHs in stars; quasar continuity-equation precedents; and Hawking-star population and growth papers. I found no statement of these formulas for Hawking stars. The method itself is established for quasars. I read the source paper's abstract page only (its PDF was unreadable to the tool), most of the HTML of 2312.06782, and only a search summary of 2406.17052. I did not read the Small & Blandford full text. NOT FOUND therefore means not found in a limited search.

**Closest prior work**
- Caplan, Bellinger & Santarelli, constant and adaptive efficiency models: https://arxiv.org/abs/2312.07647
- Bellinger et al., Bondi and Eddington laws and ε = 0.08: https://arxiv.org/abs/2312.06782 (text read at https://arxiv.org/html/2312.06782)
- Santarelli, Caplan & Bellinger, Hawking-star population synthesis for an ultra-faint dwarf (closest population work): https://arxiv.org/abs/2406.17052
- Small & Blandford 1992, quasar luminosity function tied to black-hole growth (closest method): https://ntrs.nasa.gov/citations/19930037248
- Continuity-equation and Soltan context, seen only in search results: https://arxiv.org/pdf/1507.07318 and https://arxiv.org/html/2006.02436
