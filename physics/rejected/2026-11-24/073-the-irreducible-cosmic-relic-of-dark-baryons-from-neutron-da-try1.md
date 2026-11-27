# The irreducible cosmic relic of dark baryons from neutron dark decay

- Hypothesis: #73 Neutrons decay into the dark ([file](../../hypotheses/073-neutrons-decay-into-the-dark.md))
- Date: 2026-11-24
- Status: REJECTED by the AI check
- Novelty: see check

## Hypothesis assumed

I fix this formulation. A free neutron has total decay rate Γ = 1/τ, with τ ≈ 878 s (the bottle value). A fraction b ≈ 0.01 of decays goes to a completely invisible channel n → χ φ. Here χ carries baryon number 1 and φ carries none. Thus Γ_χ = b/τ ≈ 1.14 × 10^-5 s^-1.

The masses satisfy 937.993 MeV < m_χ + m_φ < 939.565 MeV (lower limit from nuclear stability) and |m_χ − m_φ| < 938.783 MeV (so that χ and φ are stable).

## Result

Let Y_χ be the number of χ particles per primordial baryon after nucleosynthesis, and let Y_p be the primordial helium-4 mass fraction. The neutrons present before nucleosynthesis unavoidably leave behind

**Lower bound:** Y_χ ≥ b (Y_p/2)(t_*/τ), up to percent-level corrections,

for any time t_* before substantial helium production. With Y_p = 0.247 and t_* = 200 s, this gives **Y_χ ≳ 2.7 × 10^-4**.

**Estimate:** Y_χ ≈ b (Y_p/2)[exp(t_N/τ) − 1],

where t_N is the effective neutron capture time. With t_N ≈ 240 s, **Y_χ ≈ 4 × 10^-4**. The range t_N = 200 to 260 s gives 3.2 to 4.3 × 10^-4.

Consequences:

- About one primordial baryon in 2500 is now a cold dark χ particle.
- ω_χ ≈ Y_χ ω_b ≈ 9 × 10^-6, about 7 × 10^-5 of the dark matter.
- The CMB-era visible baryon density is lower than the baryon density before BBN, scaled to the same epoch, by the fraction Y_χ.

## Why it matters

The hypothesis predicts a minimum dark baryon relic without assuming that χ was ever in thermal equilibrium. The rate that sets it is the same laboratory rate that fixes the lifetime gap. It is also insensitive to reheating details, provided the universe was once hot enough for n and p to equilibrate (T of a few MeV).

If χ makes up all the dark matter, more than 99.9% of it must have another origin. I have not seen this formula stated, but I have not done an exhaustive literature search.

## Logic

1. **Source equation.** Let X_n be the number of free neutrons per primordial baryon. Cosmic expansion cancels in this ratio, so dark decay alone gives dY_χ/dt = Γ_χ X_n. Other production processes only add to Y_χ. With negligible destruction (step 6),
   Y_χ ≥ Γ_χ I, where I = ∫ X_n dt.

2. **No early-time divergence.** Since X_n ≤ 1 and is near 1/2 at high T, times t ≲ 1 s contribute less than 1 s to I. Time dilation is negligible for T ≲ 1 MeV.

3. **Neutron count at t_*.** Neutrons now in helium-4 number Y_p/2 per baryon (two per four baryons). Conversion p → n is negligible after 200 s, so these neutrons already existed at t_*. At t_* = 200 s, T ≈ 0.081 MeV from t ≈ 1.32 s (MeV/T)^2. The Saha relation
   X_d ≈ 16.4 η (T/m_p)^(3/2) exp(B_d/T) X_n X_p
   with η = 6 × 10^-10 puts only about 0.6% of neutrons in deuterium. The d-d burning rate implies a loss to helium of order 1%. Hence X_n(t_*) ≥ Y_p/2 up to a correction of about 1%.

4. **Lower bound.** X_n begins at its equilibrium value, X_n^eq/X_p^eq ≈ exp(−Q/T), with Q = 1.293 MeV. This falls as T drops, so X_n lags above it. Net weak conversion is therefore n → p, and dark decay and capture also remove free neutrons, so X_n is nonincreasing. Then
   I ≥ ∫_0^{t_*} X_n dt ≥ t_* X_n(t_*) ≥ t_* Y_p/2 (up to 1%).
   Numerically I ≥ 200 s × 0.1235 ≈ 24.7 s, or 24 s with a margin for the correction. Multiplying by Γ_χ gives 2.7 × 10^-4.

5. **Estimate.** After weak freeze-out, approximate X_n(t) = (Y_p/2) exp[(t_N − t)/τ] for t < t_N, with rapid capture at t_N. Then
   I ≈ (Y_p/2) τ [exp(t_N/τ) − 1] = 0.1235 × 878 s × 0.314 ≈ 34 s,
   so Γ_χ I = 3.9 × 10^-4. Extending the exponential back to t = 0 neglects a correction of order 1 s, or a few percent, from the pre-freeze-out abundance.

6. **Survival.** The mass window forbids χ decay. Baryon number forbids χχ → φφ, and there is no χ-bar population to annihilate with. Inverse decay χφ → n needs φ, and the only guaranteed φ particles come from the same decays, at density of order 10^-13 per photon.

7. **The relic is cold.** For massless φ the recoil speed is at most about 1.7 × 10^-3 c. The parent thermal speed, (3T/m)^(1/2) ≈ 0.015 c at 0.07 MeV, dominates. Redshifting by T_0/T ≈ 3.4 × 10^-9 gives a present speed near 5 × 10^-11 c, about 15 mm/s without structure formation. The comoving free-streaming length is then about 0.3 kpc, so χ gravitates as cold matter on CMB scales.

8. **Checks.**
   - Dimensions: Γ_χ I, t_*/τ and t_N/τ are dimensionless.
   - Limits: b → 0 gives Y_χ → 0. For t_N ≪ τ the estimate becomes b(Y_p/2)(t_N/τ), matching the bound with t_* = t_N. Since exp(x) − 1 ≥ x, the estimate never falls below the bound evaluated at t_* = t_N.
   - Baryon density: a shift of 4 × 10^-4 is well below the percent-level agreement of BBN and CMB determinations.
   - Dark radiation: φ carries about (4 × 10^-4)(6 × 10^-10)(1.6 MeV)/(2.7 × 0.07 MeV) ≈ 2 × 10^-12 of the photon energy density, so its N_eff contribution is negligible.
   - Laboratory limits: photon and e+e- searches do not apply to the fully invisible channel. Nuclear-stability limits are respected by the mass window.
   - Neutron stars: constraints remain serious and generally require extra χ repulsion or another mechanism. They are not resolved here, and the count above does not evade them.

## Where the hypothesis is used

- Step 1 uses Γ_χ = b/τ directly. With b = 0 this guaranteed relic disappears.
- The baryon number of χ follows from baryon conservation in n → χφ, and it protects the relic in step 6.
- The assumed mass window fixes stability and recoil.
- The proportionality Y_χ ∝ b ties the relic directly to the lifetime gap.

## Extra inputs

- Radiation-dominated expansion, t ≈ 1.32 s (MeV/T)^2 after e+e- annihilation: standard.
- Initial n-p weak equilibrium and detailed balance: standard.
- Deuterium Saha equation and d-d burning rate: standard, used at order-of-magnitude accuracy.
- Y_p = 0.247, η = 6 × 10^-10, ω_b = 0.0224 and T_0 = 2.35 × 10^-4 eV: standard observational inputs. Using measured Y_p absorbs the effect of dark decay on helium.
- Baryon-number conservation, with φ carrying none: assumed.
- Stable χ and φ in the stated mass window: assumed.
- No large primordial φ or χ-bar bath and no additional process that efficiently turns χ back into n: assumed.
- No strong χ-baryon scattering that would spoil free streaming: assumed, for the coldness estimate and the CMB statement only.
- Vacuum dark decay rate unchanged in the dilute primordial plasma: assumed. This is natural because MeV-scale decay energies far exceed the nuclear-medium shifts.

## Weakest step

Step 6 is the weakest. A model with a dense dark φ bath, or with rapid χ-neutron conversion, could return χ to neutrons and invalidate the lower bound. This is excluded by assumption, not by the hypothesis.

Numerically, the main uncertainty is the effective t_N, which shifts the estimate by about 20%. The displayed lower bound avoids t_N but relies on helium production being small before 200 s. A full nucleosynthesis calculation of ∫ X_n dt would remove both approximations.

## Check report (separate AI call)
VERDICT: INVALID
NOVELTY: NOT FOUND
NOTES:

**Summary.** The number-count lower bound Y_χ ≥ b(Y_p/2)(t_*/τ) survives my checks under the stated assumptions. Two things fail:
- The mass-density and coldness conclusions do not follow from the stated mass window. This is fatal.
- The "estimate" and the claim of reheating insensitivity rest on X_n ≤ 1, which is false in a hot universe.

**ERROR 1 (fatal): the mass window does not fix m_χ, so step 7 and the ω_χ result do not follow.**

The window is 937.993 < m_χ + m_φ < 939.565 MeV and |m_χ − m_φ| < 938.783 MeV. It constrains only the sum and difference. It allows m_χ from under 1 MeV up to about 939.2 MeV, with φ carrying the rest. The submission nevertheless claims that "the assumed mass window fixes stability and recoil". It uses m_χ ≈ m_n throughout and bounds the recoil only for massless φ. That restriction is listed neither in the formulation nor under "Extra inputs". Counterexamples inside the window:

- **m_χ = m_φ = 469 MeV (sum 938 MeV).**
  - Q ≈ 1.57 MeV, so p ≈ √(2μQ) = √(2 × 234.5 × 1.57) ≈ 27 MeV and v ≈ 0.058c.
  - This is about 35 times the quoted maximum of 1.7×10^-3 c, and about 4 times the "dominant" thermal speed of 0.015c. "The parent thermal speed dominates" is false.
  - The present speed and free-streaming length (~0.3 kpc) are too small by a factor of about 4.
  - ω_χ is half the quoted value. Stable φ carries the other half and is omitted from the matter budget.
- **m_χ = 0.5 MeV, m_φ = 938.6 MeV (sum 939.1, difference 938.1).**
  - Q ≈ 0.465 MeV and p ≈ 0.83 MeV, so χ is born relativistic.
  - ω_χ ≈ Y_χ ω_b (m_χ/m_n) is about 2000 times below the claimed 9×10^-6.
  - "Cold dark χ" fails at production, and the 15 mm/s and 0.3 kpc figures fail.

So "ω_χ ≈ Y_χ ω_b ≈ 9×10^-6", "cold dark χ particle" and step 7 are not derived under the stated formulation. The dark-radiation check also assigns φ a 1.6 MeV energy, which holds only for massless φ. Adding m_φ ≪ m_n as an explicit assumption would repair this error.

**ERROR 2: step 2 and the estimate fail above T of roughly 40 MeV.**

X_n is defined as free neutrons per primordial (net) baryon. The claim "X_n ≤ 1 and near 1/2 at high T" ignores thermal n–n̄ pairs. These outnumber net baryons by many orders of magnitude at T ~ 100–150 MeV. My estimate at T = 150 MeV:
- n_n^eq ≈ 2(mT/2π)^{3/2} e^{−m/T} ≈ 1.3×10^4 MeV³.
- s ≈ 3.9×10^7 MeV³ (g_* ≈ 26), so n_n/s ≈ 3×10^-4, against n_b/s ≈ 9×10^-11.
- The effective duration is about 6×10^-6 s (age ~2×10^-5 s, Boltzmann-narrowed).
- The yield is Γ_χ × 6×10^-6 s × 3×10^-4 ≈ 2×10^-14, or about **3×10^-4 χ per baryon**, with an equal number of χ̄.

This is the same order as the claimed total of 4×10^-4. Consequences:
- "Y_χ ≈ 4×10^-4", with a range of 3.2–4.3×10^-4 attributed only to t_N, is wrong for standard reheating above the QCD scale. It omits an O(1) piece produced by the same decay.
- "Insensitive to reheating details, provided T of a few MeV" is false for the estimate and true only for the lower bound.
- "There is no χ̄ population to annihilate with" (step 6) is false. A χ̄ population comes unavoidably from n̄ → χ̄φ. It need not annihilate efficiently, but that is not shown.
- The φ density, "only from the same decays, of order 10^-13 per photon", omits this production too.
- "The visible baryon density drops by the fraction Y_χ" mixes net and total χ. The symmetric part removes no net baryon number, so the identification fails for the total relic.

Strumia (2112.09111, Sec. 5) computes this thermal-era freeze-in for n → χχχ, obtaining Y ≈ 10^-13 (n/s), about 10^-3 χ per baryon. This confirms the order of magnitude. The lower bound is untouched, because production only adds.

**Step by step**

- **Formulation:** Choosing n → χφ with b = 0.01 is a declared specialization. Γ_χ = 1.14×10^-5 s^-1 is correct. The sum/difference form of the window matches Fornal–Grinstein, whose lower limit is 937.900; I did not check the 937.993 value.
- **Step 1:** Correct as an inequality, given negligible destruction.
- **Step 2:** Wrong at high T (Error 2). Harmless for the bound.
- **Step 3:** Reproduced. At 200 s, T = 0.081 MeV and Saha gives X_d/X_n ≈ 0.5–0.6%. My integrated d-d loss is about 1%.
- **Step 4:** Acceptable with X_n as the net count below ~10 MeV. The bound is 2.8×10^-4, or 2.7×10^-4 with margin.
- **Step 5:** Arithmetic is correct (3.9×10^-4; 3.2–4.3×10^-4 for 200–260 s). The "≈" for the total relic fails by Error 2.
- **Step 6:** The χ̄ statement is wrong. Survival is otherwise plausible and partly assumed. Stability from the mass window also needs no χ–n mixing or equivalent dark charge when m_χ exceeds m_p + m_e; this is covered only by "assumed stable".
- **Step 7:** Free-streaming arithmetic reproduces ~0.3 kpc, but only for light φ. Invalid over the claimed window (Error 1).
- **Step 8:** Dimensions and the b → 0 and t_N ≪ τ limits are fine. The existing-bounds check omits the well-known tension between b ≈ 1% and the Standard Model lifetime derived from the measured axial coupling g_A. Since b is assumed, this is a missing disclosure and not a refutation.
- **Triviality:** The surviving core is a short estimate, (dark branching) × (fraction of neutrons decaying before capture). It is simple but not a restatement of the hypothesis.

**Searches and closest prior work**

I searched for: neutron dark decay with BBN relic abundance; irreducible freeze-in of dark baryons with 1% branching and helium abundance; and Karananas–Kassiteridis, Bringmann–Cline–Cornell and Fornal review cosmology. I did not find the formula b(Y_p/2)[exp(t_N/τ) − 1] or the bound.

- https://arxiv.org/abs/2112.09111 (Strumia): closest. Freeze-in from thermal neutron decays. Footnote 4 explicitly mentions and neglects "later out-of-equilibrium decays at BBN", the effect computed here, because the dark branching ratio is about 1%.
- https://arxiv.org/abs/2012.09865 (Cosmological and astrophysical probes of dark baryons): BBN with a free initial χ abundance. The fetched summary reports no yield from neutron decay.
- https://arxiv.org/abs/1805.03656 (Karananas, Kassiteridis): thermal freeze-out relic, not BBN-era decay.
- https://arxiv.org/abs/2403.08666 (The neutron decay anomaly, neutron stars and dark matter): n → χφ with relic and BBN constraints. Full text was unreadable in my fetch, seen only through search summaries.
- https://arxiv.org/abs/1810.08215 (Bringmann, Cline, Cornell) and https://arxiv.org/abs/2005.00714: related cosmology, seen only through search summaries.
- https://arxiv.org/abs/1801.01124 (Fornal, Grinstein): source of the mass conditions; it constrains only the sum and difference. The 2306.11349 review was not opened.

NOT FOUND is limited to these searches and partial readings.
