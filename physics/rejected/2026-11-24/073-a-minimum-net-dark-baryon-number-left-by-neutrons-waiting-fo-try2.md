# A minimum net dark baryon number left by neutrons waiting for nucleosynthesis

- Hypothesis: #73 Neutrons decay into the dark ([file](../../hypotheses/073-neutrons-decay-into-the-dark.md))
- Date: 2026-11-24
- Status: REJECTED by the AI check
- Novelty: see check

## Hypothesis assumed

A free neutron has total decay rate 1/τ with τ = 878 s (bottle value). A fraction b = 0.01 of decays goes to n → χφ, so Γ_χ = b/τ = 1.14 × 10^-5 s^-1. χ carries baryon number 1, and φ is a boson carrying none.

I fix a light-φ version:

- m_φ < 0.1 MeV
- m_χ + m_φ > 937.993 MeV (nuclear stability)
- m_χ < m_p + m_e = 938.783 MeV (blocks χ → p e ν̄)

Hence 937.893 MeV < m_χ < 938.783 MeV, and Δ = m_n − m_χ lies between 0.782 and 1.672 MeV. All mass-dependent statements below use this version only.

## Result

Let D be the net dark baryon number (χ minus χ̄) that is transferred from visible matter **after T = 10 MeV** and survives, per visible baryon today. Let Y_p be the helium-4 mass fraction. Then, for a time t_* before appreciable helium synthesis,

**D ≥ (1 − ε) b (Y_p/2)(t_*/τ).**

Here ε collects small corrections. For t_* = 180 s, I estimate ε ≲ 0.5%. With Y_p = 0.247 this gives

**D ≥ 2.5 × 10^-4.**

The inverse decay χφ → n cannot undo this, even if φ has a full thermal bath at the photon temperature. The returned fraction is at most

**(π²/6)(2 A Γ_χ/Δ²) < 8.1 × 10^-5, with A = 1.32 s MeV².**

Thus the net visible baryon number per comoving volume falls by at least 0.025% between T = 10 MeV and today. The associated χ matter has ω ≥ D ω_b ≈ 5.6 × 10^-6.

This is not a claim about the total number of χ plus χ̄. Thermal n and n̄ decays at T of order 100 MeV can add a comparable, nearly symmetric population if the universe was that hot. Equal numbers of χ and χ̄ contribute nothing to D.

## Why it matters

The laboratory branching fraction and the observed helium abundance together fix a floor on a cosmological baryon transfer. The floor requires no thermal dark sector and does not depend on the history above 10 MeV. It is far below the dark matter density, so this contribution alone cannot be the dark matter. It is also below present percent-level tests of baryon-density agreement, so it is a target rather than a current exclusion.

I have not seen this bound stated. The BBN-era effect is reportedly mentioned and neglected in arXiv:2112.09111, according to the checker's notes; I did not open that paper.

## Logic

1. **Variables.** Let X_n(t) be free neutrons in a comoving volume divided by the fixed number of visible baryons in that volume today. Start at t_i with T = 10 MeV. Thermal nucleon pairs are then negligible: their density carries exp(−94) ~ 10^-41, against a baryon-to-photon ratio of about 6 × 10^-10. X_n is therefore an ordinary net neutron count from t_i on.

2. **Evolution.** Let d(t) be the net dark baryon number transferred after t_i that has not returned. Decay of n and n̄, and inverse decay of χ and χ̄, act linearly with equal rates for particles and antiparticles. Hence
 d′ = Γ_χ X_n − R(t) d, with d(t_i) = 0.
 Its solution is D = Γ_χ ∫ X_n(t) exp[−∫_t^∞ R dt′] dt. χχ̄ annihilation changes the total but not the net number.

3. **Bound on inverse decay.** For χ much heavier than φ, detailed balance gives R = Γ_χ f_φ(E) up to percent-level recoil and spin-statistics corrections, with E ≈ Δ. Suppose f_φ does not exceed the Bose value at the photon temperature T. Then
 R ≤ Γ_χ/(e^{Δ/T} − 1).
 Use t = A/T² and x = Δ/T, so dt = (2A/Δ²) x dx. Then
 ∫ R dt ≤ (2AΓ_χ/Δ²) ∫_0^∞ x dx/(e^x − 1) = (π²/6)(2AΓ_χ/Δ²).
 Before e+e- annihilation, the true time per logarithmic interval of T is smaller than this A implies, so A = 1.32 s MeV² is conservative up to the small heating correction during annihilation. For Δ ≥ 0.782 MeV the result is 1.645 × 2.64 × 1.14 × 10^-5/0.612 = 8.1 × 10^-5. Recoil corrections cannot make this important. Therefore D ≥ (1 − 10^-4) Γ_χ ∫ X_n dt.

4. **X_n does not increase.** Weak scattering alone relaxes n/p toward r_eq = exp(−Q/T), with Q = 1.293 MeV. Since r_eq falls with time, n/p starts at and then lags above r_eq, so net weak conversion is n → p. Dark decay and capture also remove free neutrons. They do not push n/p below r_eq: the fractional fall rate of r_eq is (Q/T)/(2t), about 0.04 s^-1 at 180 s and larger earlier, far above Γ_χ. Capture matters only when r_eq is already of order 10^-7. Small neutrino-photon temperature differences arise when n/p is already well above r_eq.

5. **Neutrons available at 180 s.** Helium-4 contains Y_p/2 neutrons per visible baryon. At 180 s, T = 0.0856 MeV. After that, p → n conversion is suppressed by exp(−Q/T) ~ 3 × 10^-7, so these neutrons already existed, free or bound. Bound neutrons at that time are estimated as follows:
 - Deuterium: the Saha relation X_d ≈ 16.4 η (T/m_p)^(3/2) e^{B_d/T} X_n X_p gives X_d/X_n ≈ 0.15%.
 - Already burned: with X_d ≈ 2 × 10^-4, n_b ≈ 1.2 × 10^19 cm^-3 and d-d ⟨σv⟩ ≈ 5 × 10^-17 cm³/s, neutrons enter A ≥ 3 nuclei at about 2 × 10^-5 s^-1 per baryon. X_d² grows with an e-fold time near 7 s, so about 2 × 10^-4 have been removed, or 0.15% of Y_p/2.

 Thus X_n(t_*) ≥ 0.995 Y_p/2, with room for the approximate rates.

6. **The bound.** By step 4,
 ∫ X_n dt ≥ (t_* − t_i) X_n(t_*) ≥ (180 s)(0.1235)(0.995) ≈ 22.1 s.
 The omitted t_i is about 0.01 s, and the survival loss is below 10^-4. Multiplying by 1.14 × 10^-5 s^-1 gives D ≥ 2.5 × 10^-4.

7. **Mass density.** Net number D requires at least D χ particles per visible baryon. Their mass equals m_n within 0.2% in the fixed window, so ω ≥ 2.5 × 10^-4 × 0.0224 ≈ 5.6 × 10^-6. With Q_decay ≤ 1.6 MeV, decay recoil is at most about 1.7 × 10^-3 c, so these χ particles are nonrelativistic at production.

8. **Checks.**
 - Dimensions: Γ_χ t_* and AΓ_χ/Δ² (s MeV² × s^-1/MeV²) are dimensionless.
 - Limits: b → 0 or t_* → 0 gives a zero floor. As Δ → 0 the inverse-decay estimate diverges, correctly showing that the survival argument needs the χ-stability gap.
 - BBN and CMB: a net shift at this floor is far below percent-level baryon-density agreement. Using observed Y_p includes any dark-decay effect on helium.
 - Laboratory: for a fully invisible channel, searches for monochromatic photons or e+e- pairs do not directly apply. The mass window respects the stated nuclear limit.
 - Tensions: the Standard Model lifetime inferred from measured g_A disfavors b = 1%, and neutron stars constrain the simple channels. Neither is resolved here. The formula scales linearly if b is smaller.

## Where the hypothesis is used

Γ_χ = b/τ is the source in step 2, so b = 0 gives no transfer. Baryon conservation makes χ carry the missing baryon number. The assumed masses give χ stability, Δ, the inverse-decay bound and the mass density.

## Extra inputs

- Radiation-era clock t ≈ 1.32 s (MeV/T)^2 after e+e- annihilation: standard.
- Universe once at T ≥ 10 MeV with weak n-p equilibrium: standard assumption.
- Detailed balance, Saha equation and approximate d-d rate: standard; the numerical nuclear estimates are approximate.
- Y_p = 0.247, η = 6 × 10^-10 and ω_b = 0.0224: standard inputs.
- Invisible two-body channel and the stated light-φ mass window: assumed.
- Baryon-number conservation, stable χ, and equal rates for conjugate processes: assumed.
- φ occupation at E ≈ Δ no larger than Bose-Einstein at the photon temperature: assumed. A cold dark sector satisfies it easily.
- No other efficient process returning χ to visible baryons, such as fast χ-nucleon conversion: assumed.
- Vacuum dark width in the dilute plasma: assumed. Bose stimulation, if present, only raises the forward rate.
- Any net dark number present before 10 MeV is accounted separately from D: definition.

## Weakest step

The weakest step is the assumption that no process other than inverse decay returns χ to visible baryons. Step 3 controls χφ → n, but a specific model with large n-χ conversion in scattering would need its own rate calculation. Numerically, the few-tenths-percent correction in step 5 uses approximate deuterium rates; a BBN code would replace it with a direct integral of X_n.

## Check report (separate AI call)
VERDICT: INVALID
NOVELTY: NOT FOUND
NOTES:

**Summary.** The core estimate Γ_χ ∫X_n dt ≳ Γ_χ t_* Y_p/2 ≈ 2.5 × 10^-4 survives for a cold (empty) φ sector and zero pre-existing dark number. The stated Result claims more than this, and three of its statements do not follow. Errors A and B each have a counterexample inside the listed assumptions.

**Error A (decisive): "Thus the net visible baryon number per comoving volume falls by at least 0.025% between T = 10 MeV and today."**
- D counts only dark number transferred after t_i, with d(t_i) = 0. Let D_0 be the net dark number already present at 10 MeV, and S the survival probability against inverse decay. Baryon conservation with linear transfer gives:
 - visible loss = D − (1 − S) D_0, where 1 − S ≤ 8.1 × 10^-5.
- "Accounted separately" defines D, but it does not remove the second term from the visible baryon number. The Result also says the return "cannot undo this, even if φ has a full thermal bath" and that the floor "does not depend on the history above 10 MeV".
- Counterexample, with χ as asymmetric dark matter, D_0 ≈ 5.4. This is a benchmark initial condition in McKeen et al. 2012.09865.
 - Take Δ ≈ 0.782 MeV and φ at the photon temperature.
 - I re-evaluated 1 − S with pre-annihilation A ≈ 0.71 s MeV² (φ included), rising to about 0.95 at low T, and cut at 10 MeV. This gives 1 − S ≈ 4.4 × 10^-5, so the return is about 2.4 × 10^-4.
 - Actual forward transfer, with ∫X_n dt ≈ 31–35 s, is about 3.5–4 × 10^-4.
 - Net visible loss is about 1–1.6 × 10^-4, below the claimed 2.5 × 10^-4. For D_0 ≳ 9 the visible number rises.
- My ∫X_n dt is a hand estimate. The logical failure does not depend on it.
- The statement needs D_0 = 0, or a bound on D_0, or a cold φ. None is listed.

**Error B: the full thermal φ bath is inconsistent with the clock.**
- The Result claims robustness to φ at the photon temperature. A light scalar then adds one degree of freedom: g_* goes from 3.36 to 4.36 after e+e- annihilation, so A falls from 1.32 to about 1.16 s MeV².
- The smaller A only strengthens step 3, but it breaks steps 5 and 6, which use A = 1.32 to set T = 0.0856 MeV at 180 s.
 - Holding T = 0.0856 MeV gives t_* ≈ 158 s and a floor of 2.2 × 10^-4.
 - Holding t_* = 180 s gives T ≈ 0.080 MeV. Saha deuterium rises about 5 times and the burned fraction about 20 times, so ε is about 4% rather than ≲ 0.5%. The floor is about 2.4 × 10^-4.
- Either way the derivation does not deliver D ≥ 2.5 × 10^-4 in the case it claims to cover. A vector φ (g = 3) is worse. Such a bath is also in tension with N_eff, which the submission does not check.

**Error C: "associated χ matter has ω ≥ D ω_b" (step 7).**
- "Net number D requires at least D χ particles" holds only if the pre-10 MeV net dark number is not negative.
- If there is an initial χ̄ excess with efficient χχ̄ annihilation (which step 2 explicitly allows), the transferred χ can annihilate. The final χ abundance can be about 0.
- The floor on χ density therefore depends on the earlier history, contrary to "Why it matters".

**Step by step**
1. *Mass window and variables.* 937.893 < m_χ < 938.783 MeV, Δ in 0.782–1.672 MeV and exp(−94) ~ 10^-41 are correct. The window also opens e p → χφν through a virtual neutron for m_χ + m_φ < 938.783 MeV (hydrogen decay). This is unmentioned; it adds to D and does not harm the floor.
2. *Evolution.* Linear and correct for D alone. The D_0 term is dropped from the visible budget (A).
3. *Inverse decay.* Detailed balance gives R = Γ_χ (g_n/g_χ) f_φ. The spin factor is omitted, but φ is a boson, so χ is a fermion with g_χ ≥ 2, and the bound holds. ∫x/(e^x − 1) = π²/6, and 8.1 × 10^-5 reproduces.
4. *Monotonic X_n.* Acceptable at D_0 = 0. The source R D_0 from pre-existing χ is omitted from the list of processes.
5. *Neutrons at 180 s.* T, n_b and the 7 s e-fold reproduce. Using the d-d formula from memory I get ⟨σv⟩ ≈ 4 × 10^-17 cm³/s, close enough. The coefficient 16.4 belongs to the deuterium mass fraction (2n_d/n_b); per baryon it is 8.2. The submission mislabels X_d, conservatively. ε ≲ 0.5% holds only with no extra radiation (B).
6. *Bound.* 180 × 0.1235 × 0.995 = 22.1 s, and × 1.139 × 10^-5 = 2.52 × 10^-4. Correct for cold φ, with under 1% headroom over the quoted 2.5 × 10^-4.
7. *Mass density.* 5.6 × 10^-6 and recoil ≤ 1.7 × 10^-3 c reproduce. The inference fails as in C.
8. *Checks.* Dimensions and the b → 0 limit are fine. N_eff is missing for the thermal φ case.

**Use of hypothesis and triviality.** b = 0.01 is used linearly and not strengthened. The specific channel, mass window and stable χ are extra assumptions and are disclosed. The surviving result is close to the one-line estimate Γ_χ t X_n, but it is not a restatement of the hypothesis.

**Repair.** Assume empty φ (or include its energy density), state D_0 = 0 or carry −(1 − S) D_0, and restrict the ω claim to D_0 ≥ 0.

**Searches.** Queries covered neutron dark decay with BBN, inverse decay, minimum relic abundance or freeze-in from neutron decays, baryon-to-photon shift, and the deuterium bottleneck. I read papers through automated page extraction, not line by line. I found no published helium-based floor of this form.

Closest prior work:
- https://arxiv.org/abs/2112.09111 (Strumia). A footnote says the later out-of-equilibrium neutron decays at BBN can be neglected, citing the ~1% branching. This is the same effect, without a floor or helium formula.
- https://arxiv.org/abs/2012.09865 (McKeen et al.). Coupled Boltzmann equations for n ↔ χ at BBN with dipole transitions and inverse decays; includes m_χ < m_n, stable χ, and n_χ/n_b = 5.4 and 0.01 benchmarks. The closest machinery.
- https://arxiv.org/abs/2305.01727. Freeze-in of φ from thermal n and n̄ decays and nπ scattering; no net-number floor.
- https://arxiv.org/abs/2210.12031. BBN versus neutron lifetime; no loss of baryons to dark particles.
- https://arxiv.org/abs/2403.08666. n → χφ as a dark matter model (seen only in search results).
- https://arxiv.org/abs/1801.01124 and https://arxiv.org/abs/2306.11349. The hypothesis sources cited in the submission (not opened).
