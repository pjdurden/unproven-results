# Energy-entropy ceiling on white-hole remnant dark matter and the failure of the quartic lifetime

- Hypothesis: #38 White-hole remnants are dark matter ([file](../../hypotheses/038-white-hole-remnants-are-dark-matter.md))
- Date: 2026-11-24
- Status: REJECTED by the AI check
- Novelty: see check

## Hypothesis assumed
I fix this formulation:

- Each black hole of initial mass M evaporates by Hawking emission in a time t_ev proportional to M^3. It then tunnels into a white-hole remnant of mass m, the Planck mass, whatever the value of M.
- Remnants make up a fraction f of the dark matter today.
- The remnant lifetime is set by the stored interior and is written τ = κ t_P x^4, with x = M/m. The literature scaling is κ of order 1.

The holes are assumed to form and evaporate in the present expanding phase. This is an extra input (E1 below). Formation before a bounce is not covered.

## Result
Use natural units, ħ = c = k_B = 1, with G = 1/m^2.

**(a) Ceiling.** For a component of initial mass M = x m,

f ≤ (x_*/x)^(5/2), with x_*^(5/2) = (3/4) (m/Q) [5/(π^3 g a^2)]^(1/4).

Here t_ev = a t_P x^3, g is the effective number of relativistic species at evaporation, and Q = ρ_DM,0/s_0 ≈ 0.44 eV is the measured dark-matter energy per unit entropy. For a ≈ 80 and g ≈ 107, x_* ≈ 4.6 × 10^10. Full dark matter (f = 1) therefore needs **M ≲ 1.0 × 10^6 g**.

**(b) Lifetime.** If f = 1, then τ ≲ 0.25 κ seconds. Survival to the present age requires

**κ ≳ 2 × 10^18.**

**(c) Fraction.** If κ = 1, surviving remnants need M ≳ 3.7 × 10^10 g, and they can supply at most

**f ≲ 10^-11.**

With t_0 the present age, τ ≥ t_0 gives f ≤ 4 × 10^-12 κ^(5/8) at g = 107. The weak g^(-1/4) dependence raises the κ = 1 coefficient to about 10^-11.

So three statements are incompatible: remnants are all of the dark matter, their parents evaporated in our expanding phase, and κ is of order 1.

## Why it matters
Hawking evaporation releases M/m times the remnant's rest energy. The ambient radiation must be able to contain that energy, which forces small parents. The quartic lifetime law forces large parents. The two demands miss each other by a factor of about 4 × 10^4 in mass, or about 10^18 in κ. A viable version needs much slower information release, a lifetime not controlled by M^4, or parents from before a bounce. The result restricts the hypothesis through cosmology without detecting a remnant.

The f = 1 ceiling near 10^6 g closely matches the known abundance condition for Planck relics after black-hole domination. I claim no novelty for that number. I have not seen the resulting bounds on κ and f(κ) stated, but I have not done a literature search.

## Logic
1. **Remnant yield.** Every remnant has mass m, so today n_0 = f ρ_DM,0/m. Define Y_0 = n_0/s_0 = fQ/m. Using ρ_DM,0 ≈ 1.26 × 10^-6 GeV cm^-3 and s_0 ≈ 2891 cm^-3 gives Q ≈ 4.4 × 10^-10 GeV and Q/m ≈ 3.6 × 10^-29.

2. **Monotonicity.** After evaporation, comoving remnant number cannot increase and comoving entropy cannot decrease. Hence just after evaporation n/s ≥ Y_0. Later entropy production or remnant decay only strengthens the bound.

3. **Energy containment.** Each parent injects energy (x - 1)m ≈ xm. Immediately afterward the thermal bath contains this energy:
x m n ≤ ρ_r = (3/4) T s.
Dividing by s and using step 2,
x f Q ≤ (3/4) T_ev.
Both sides are energies, as required.

4. **Maximum temperature.** For a flat universe with 0 ≤ w ≤ 1/3 up to evaporation, H ≤ 2/(3t). The age t is at least t_ev, so
ρ_r ≤ ρ_tot = 3H^2m^2/(8π) ≤ m^2/(6π t_ev^2).
With ρ_r = π^2 g T^4/30,
T_ev ≤ [5 m^2/(π^3 g t_ev^2)]^(1/4).
Substituting t_ev = a x^3/m gives
T_ev ≤ m [5/(π^3 g a^2)]^(1/4) x^(-3/2).

5. **Ceiling.** Steps 3 and 4 give
f x^(5/2) ≤ (3/4)(m/Q)[5/(π^3 g a^2)]^(1/4),
which is (a). The bracket to the power 1/4 is 0.0220 for a = 80 and g = 106.75, so the right side is 4.6 × 10^26 and x_* = 4.6 × 10^10.

6. **Check at saturation.** At x_*, t_ev ≈ 4 × 10^-10 s and T_ev ≈ 27 GeV. This is far earlier and hotter than nucleosynthesis, so the f = 1 endpoint is not already excluded by it. Using g ≈ 86 there changes x_* by about 2 percent.

7. **Lifetime at f = 1.** τ ≤ κ t_P x_*^4 ≈ κ(5.39 × 10^-44 s)(4.6 × 10^42) ≈ 0.25 κ s. Requiring τ ≥ t_0 = 4.35 × 10^17 s gives κ ≳ 1.7 × 10^18.

8. **Fraction at given κ.** Survival requires x ≥ x_s = (t_0/(κt_P))^(1/4) ≈ 1.7 × 10^15 κ^(-1/4). Inserting this in (a) gives f ≤ 4 × 10^-12 κ^(5/8) at g = 107.

9. **Direct check at κ = 1.** Here M ≈ 3.7 × 10^10 g and t_ev ≈ 2 × 10^4 s. With g ≈ 3.4, T_ev ≲ 9 keV. Step 3 then gives
f ≤ 0.75 × 9 × 10^3 eV/(0.44 eV × 1.7 × 10^15) ≈ 9 × 10^-12,
confirming (c). Nucleosynthesis limits on energy injection at this time are stronger, so (c) is conservative.

10. **Limits.** As f → 0, the mass ceiling disappears. As κ → ∞ (stable remnants), only the relic-abundance ceiling M ≲ 10^6 g survives at f = 1. If remnants had mass μm, step 3 would become xfQ/μ ≤ (3/4)T, so x_* scales as μ^(2/5).

## Where the hypothesis is used
- Step 1 uses a universal Planck-mass endpoint and its identification with dark matter. These convert a measured density into a number of evaporated parents.
- Step 3 uses the claim that each remnant is the endpoint of a nearly complete evaporation. This fixes the energy release per dark-matter particle at about xm.
- Steps 7 and 8 use the interior-controlled lifetime τ = κ t_P x^4. Without a memory of M in the remnant, (b) and (c) do not follow.

## Extra inputs
- **E1 (assumed):** Parents form and evaporate after the last bounce or inflation, with negligible growth by accretion or mergers.
- **E2 (assumed):** Narrow parent mass distribution. Extended distributions obey (a) per narrow mass bin. Because the ceiling falls as x^(-5/2), summing logarithmic bins above x_s changes the total by only an order-one factor.
- **E3 (standard):** Semiclassical Hawking evaporation until M is near m, with Standard Model emission, t_ev ≈ 4 × 10^-28 s (M/g)^3, hence a ≈ 80. Spin and charge are neglected.
- **E4 (standard):** Flat Friedmann equation. **(assumed):** 0 ≤ w ≤ 1/3 from formation to evaporation, which covers radiation domination and black-hole domination.
- **E5 (assumed):** Evaporation is treated as instantaneous, and its products thermalize promptly, with g_s ≈ g. Gravitons and, at late times, neutrinos carry a minority of the energy.
- **E6 (standard):** Comoving thermal entropy does not decrease, and measured values are used for ρ_DM,0, s_0 and t_0.
- **E7 (assumed):** A single κ applies to all parents. It is required that τ ≥ t_0, meaning the typical remnant survives.

## Weakest step
The weakest input is E1. Parents from a contracting phase before a bounce could evade the argument because their Hawking radiation need not appear in the present entropy budget. Within E1, the weakest technical point is prompt thermalization in step 3. It is secure near 27 GeV but incomplete at 9 keV, where gravitons and neutrinos do not join the plasma. This alters (c) by an order-one factor, small compared with the factor of 10^11 by which f falls short of unity. Finally, (b) and (c) bound only the quartic law: a remnant whose lifetime is exponentially long or unrelated to M escapes them, though it must still satisfy (a).

## Check report (separate AI call)
VERDICT: INVALID
NOVELTY: KNOWN

NOTES:

The arithmetic is nearly clean. INVALID rests on points A and B. The incompatibility the submission presents as its main result is already published.

**A. The hypothesis is strengthened (affects b, c and the headline).**
- The given hypothesis says only "long-lived", with information "released very slowly". It contains no lifetime formula.
- The submission puts τ = κ t_P x^4, "literature scaling κ of order 1", under "Hypothesis assumed". It is missing from the Extra inputs. E7 says only that κ is the same for all parents.
- "Where the hypothesis is used" then credits the quartic law to the hypothesis. It is an extra dynamical assumption and had to be listed as one.
- The physics is also contested. arXiv:2504.05492 says M^4 comes from Preskill's *lower bound* (τ ≥ M^4), is often assumed saturated without detailed justification, and should be M^5. If M^4 is only a floor, κ ≥ 1 is expected and κ ≳ 10^18 contradicts nothing.
- The submission says (b) and (c) bound only the quartic law, but never says that κ ~ 1 is a saturated lower bound.
- With τ ~ t_P x^5, survival needs x ≳ (8×10^60)^(1/5) ≈ 1.5×10^12. That is M ≳ 3×10^7 g, still above the 10^6 g ceiling, but the gap falls from 4×10^4 to about 30. The stated gaps therefore depend strongly on this unlisted input.

**B. Step 3 is not a valid inequality for actual Hawking evaporation.**
- It asserts x m n ≤ ρ_r just after evaporation. Evaporation is continuous, M(t) = M(1 − t/t_ev)^(1/3), and early quanta redshift, so ρ_r can be *less* than x m n.
- I computed the surviving fraction at t_ev:
  - For a ∝ t^(2/3): (1/3)B(1/3, 5/3) ≈ 0.81.
  - For a ∝ t^(1/2): (1/3)B(1/3, 3/2) ≈ 0.84.
- The correct containment condition is thus weaker by about 1.2, with x_* higher by about 8–9%. The approximation errs in the non-conservative direction.
- E5 declares the approximation "instantaneous", but (a) is given as a ceiling with two significant figures. No error is assigned, and "weakest step" discusses only thermalization, calling step 3 "secure near 27 GeV". The order of magnitude survives. The stated bound as derived does not.

**C. Smaller defects.**
- (b) is rounded the wrong way. The derivation gives κ ≳ 1.7×10^18 but the result states κ ≳ 2×10^18, which excludes allowed values.
- "Three statements are incompatible" omits its dependence on E2–E5 and E7.
- At about 10 keV, g_s = 3.9 and g = 3.4, so E5's g_s ≈ g fails by about 16%. Neutrinos, including hard ones from the holes, never join the plasma, so ρ_r = (3/4)Ts cannot describe all injected energy there. The effect is order one, as the submission admits, but (c) is an estimate and not a ceiling.
- Consistency with existing bounds is thin. BBN is dismissed as "stronger", with no number or citation. It is the standard exclusion at M ~ 10^10 g.

**Steps checked**
1. Q ≈ 4.36×10^-10 GeV and Q/m ≈ 3.6×10^-29. Correct.
2. The monotonicity argument is correct.
3. ρ/s = 3T/4 is correct. The containment inequality fails (B).
4. From d(1/H)/dt = (3/2)(1+w) ≥ 3/2, H ≤ 2/(3t). ρ ≤ m²/(6πt²) and T^4 ≤ 5m²/(π³ g t²) follow. Correct under E4.
5. Bracket^(1/4) = 0.0220, right side 4.6×10^26, x_* = 4.6×10^10, M ≈ 1.0×10^6 g. Correct given step 3. The t_ev coefficient gives a ≈ 76–77, so 80 is acceptable.
6. t_ev ≈ 4.3×10^-10 s and T ≈ 27 GeV. Correct.
7. τ ≈ 0.25κ s and κ ≳ 1.7×10^18. Arithmetic correct (see A and the rounding point).
8. x_s = 1.7×10^15, M = 3.7×10^10 g, f ≤ 4×10^-12 κ^(5/8). Arithmetic correct.
9. t_ev ≈ 2×10^4 s, T ≈ 9 keV, f ≲ 9×10^-12. Arithmetic correct, with the caveat in C.
10. The limits and the μ^(2/5) scaling are correct. Dimensions are consistent throughout. No named theorem is misapplied.

**Novelty**

I searched for white-hole remnant dark matter constraints, M^4 lifetime constraints, and Planck-relic abundance from evaporating PBHs near 10^6 g. I read papers through fetched summaries of HTML or abstract pages, so I did not check each equation line by line.

- Closest: Barrau et al., "Closer look at white hole remnants". It takes τ ~ M^4, gets 10^10 g < M < 10^15 g, and limits the initial BH fraction to about 10^-24 for holes formed at reheating. It concludes that the remnant density "must be totally negligible", mainly because the released entropy conflicts with nucleosynthesis. Contracting-phase production survives in a restricted parameter space. This is the submission's conclusion, its mechanism and its E1 loophole. https://arxiv.org/abs/2101.01949
- Barrau et al., "Clarifications on black/white hole metastable relics as dark matter" (Oct 2026). It says the M^4 window is not viable because of BBN and CMB, and that M^5 reopens 10^7–10^9 g. It accepts Ω ~ 1 for 1 g < M < 10^9 g, which conflicts with this submission's 10^6 g ceiling. The submission does not address that. https://arxiv.org/abs/2610.31226
- M^5 lifetime, with M^4 as a lower bound: https://arxiv.org/abs/2504.05492
- Original proposal (M^4, 10^10–10^15 g, pre-big-bang alternative): https://arxiv.org/abs/1805.03872
- Pre-big-bang remnants: https://arxiv.org/abs/1805.03224
- Carr et al. review, with the relic upper mass limit set by PBHs dominating before evaporation (from a search snippet): https://arxiv.org/abs/1607.06077
- Recent preprint saying about 10^3 kg (10^6 g) marks Planck-relic overproduction (from a search snippet): https://arxiv.org/abs/2605.28953

I did not find the explicit κ ≳ 10^18 or the f ∝ κ^(5/8) formula. They are a one-line combination of the known relic ceiling with the assumed lifetime law, so KNOWN applies to the substantive result.
