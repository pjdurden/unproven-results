# Planckian ceiling on Arrhenius prefactors, and a forced end to enthalpy-entropy compensation series

- Hypothesis: #92 Planckian time is a universal speed limit ([file](../../hypotheses/092-planckian-time-is-a-universal-speed-limit.md))
- Date: 2026-11-24
- Status: REJECTED by the AI check
- Novelty: see check

## Hypothesis assumed
The hypothesis is ambiguous, so I fix this form. Let Γ(T) be the rate of an exponential, energy-exchanging (inelastic) relaxation mode of a many-body system in linear response about equilibrium at temperature T. Then

Γ(T) ≤ c k T/ħ,

with one constant c of order 1 for all systems and temperatures. Numbers below use c = 1. Elastic momentum scattering and coherent dephasing are excluded. Only the bound is used, not its saturation by strange metals.

## Result
**(A) Prefactor ceiling.** Suppose a mode follows Γ = A exp(-H/kT), with A and H constant, on a window T1 ≤ T ≤ T2 with kT2 ≤ H. Then

A ≤ (cH/ħ) g(kT2/H), where g(x) = x e^{1/x}.

This is the strongest condition on A that the hypothesis gives from this window. If the law persists up to kT2 = H, the ceiling takes its smallest value, with no temperature in it:

ħA ≤ e c H, where e = 2.718...

**(B) Compensation cutoff.** Suppose a family of modes with different H obeys the Meyer-Neldel (compensation) rule A(H) = A0 exp(H/kT_M), and each member is Arrhenius up to a common T2 > T_M. Then every member obeys

H ≤ H_max = ln(c k T2/ħA0) / (1/kT_M - 1/kT2).

Moreover, if any member is Arrhenius at T_M itself, then

ħA0 ≤ c k T_M.

An unbounded compensation series is therefore impossible on any window extending above T_M.

## Why it matters
Activated relaxation seems far from Planckian physics, because its rate is exponentially small at low T. The hypothesis still constrains it: very large fitted prefactors (large activation entropies) must either be tied to large barriers or lose Arrhenius form before a predictable temperature.

Illustration of (B), with chosen rather than measured numbers: T_M = 460 K, A0 = 10^9 s^-1, T2 = 600 K, c = 1.

- kT2/ħ = 7.86 x 10^13 s^-1, so the logarithm is 11.27.
- 1/kT_M - 1/kT2 = 25.23 - 19.34 = 5.89 per eV.
- Hence H_max ≈ 1.9 eV.

A 2.5 eV member of this family, still Arrhenius at 600 K, would relax at about 2.5 x 10^15 s^-1, roughly 30 times the Planckian rate. Within the stated assumptions, such a member would falsify the hypothesis for c = 1.

## Logic
1. Apply the hypothesis at each T in the window: A exp(-H/kT) ≤ c k T/ħ. Therefore A ≤ (c k T/ħ) exp(H/kT).

2. Set x = kT/H. The condition becomes A ≤ (cH/ħ) g(x) for all x in [x1, x2], with g(x) = x e^{1/x}. Thus A ≤ (cH/ħ) min g.

3. g'(x) = e^{1/x}(1 - 1/x), which is negative for 0 < x < 1 and zero at x = 1. For x2 ≤ 1 the minimum is at x2, which proves the inequality in (A). Since g(1) = e, reaching x2 = 1 gives ħA ≤ e c H.

4. Insert A = A0 exp(H/kT_M) into step 1 at T = T2 and take logarithms:
 H(1/kT_M - 1/kT2) ≤ ln(c k T2/ħA0).

5. For T2 > T_M the bracket is positive. Dividing by it gives H_max. If the logarithm is negative, no member with H ≥ 0 is allowed.

6. At T = T_M the two exponentials cancel and every member has Γ = A0. Step 1 then gives ħA0 ≤ c k T_M.

7. Is T2 the best place to evaluate (B)? Let b = 1/kT, b_M = 1/kT_M, L = ln(c/(ħA0 b)) and F(b) = L/(b_M - b). Then
 dF/db = [L - (b_M - b)/b]/(b_M - b)^2.
 This is positive exactly when F > 1/b, that is, when F > kT. So F decreases with T as long as F exceeds kT, and its stationary value is F = kT. In the barrier regime H_max > kT2, raising T2 tightens the cutoff, consistent with step 3.

**Dimensions.** A and H/ħ are inverse times and g is dimensionless. In (B) the logarithm is dimensionless and its divisor is an inverse energy, so H_max is an energy.

**Limits.**
- ħ → 0: both ceilings diverge, so classical activated dynamics is unconstrained.
- T2 → T_M from above, with ħA0 < c k T_M: H_max → infinity. The cutoff disappears because all rates meet at A0 there.
- kT2/H → 0: g diverges, so deeply activated data alone give almost no constraint.

**Consistency.**
- The Eyring form (kT/h) e^{-H/kT} (constant H, zero activation entropy) is 1/(2π) times kT/ħ at most, so it obeys the hypothesis for c ≥ 1/(2π).
- Harmonic one-dimensional transition-state theory has A = ω0/2π. A semiclassical barrier holding at least one quantum has H ≥ ħω0, so ħA ≤ H/(2π), which satisfies (A) for c = 1.
- At kT2 = H/5, g = 0.2 e^5 ≈ 29.7. For H = 0.1 eV this allows A up to 4.5 x 10^15 s^-1, so ordinary attempt rates of 10^12 to 10^13 s^-1 are not in conflict.

## Where the hypothesis is used
In step 1, at every temperature in the window for (A), at T2 for (B), and at T_M in step 6. The linear factor T in the bound produces g(x), its minimum at kT = H, and the constant e. Without the hypothesis, Arrhenius and Meyer-Neldel fits put no upper limit on A or H.

## Extra inputs
- Arrhenius law with constant A and H on the stated window: assumed. Any drift in H or A with T must be included in a real test.
- Meyer-Neldel rule with common A0 and T_M (part B only): assumed, an empirical regularity in some materials.
- The measured Γ is a true relaxation rate: assumed. For two-state kinetics Γ = k_f + k_b, so k_f ≤ Γ and the ceilings also hold for an Arrhenius forward rate.
- The same stable or metastable phase over the whole window: assumed.
- Barrier regime kT2 ≤ H: assumed for (A) and the optimality remark. The inequality in (B) does not need it.
- Elementary calculus: standard.
- Eyring and harmonic transition-state theory: standard, used only as consistency checks.

## Weakest step
The weakest step is applying a Planckian bound to activated modes, and the unknown value of c. The bound is mostly discussed for quasiparticle or current relaxation, and a fitted hopping or conductivity prefactor is not automatically a relaxation rate. The closed form ħA ≤ e c H needs Arrhenius behavior up to kT = H, where barrier-crossing theory is normally unreliable. The finite-window form of (A) and the cutoff (B) are therefore the usable statements. H_max changes with c only as ln c/(1/kT_M - 1/kT2), about 0.12 eV for a factor of 2 in the illustration. However, fitted T_M and A0 are often strongly correlated, so a test should compare actual rates near T2 rather than extrapolated prefactors.

## Check report (separate AI call)
VERDICT: INVALID

NOVELTY: NOT FOUND

NOTES:

**Summary.** The main inequalities and numbers are algebraically correct; I found no error in the core algebra. I answer INVALID for three reasons:
- Part (B), and (A) on its stated window, only restate the hypothesis at one temperature.
- One consistency check contradicts the submission's own definition of Γ.
- The required comparison with existing relaxation bounds is missing.

The first reason is partly a judgement about significance. The second is a definite but local and repairable error.

**Step by step**

1. **Step 1: correct.** It is direct substitution of Γ = A e^{-H/kT} into Γ ≤ ckT/ħ. Restricting to inelastic, exponential, linear-response modes is a declared narrowing. Allowing arbitrary c is a weakening. Neither strengthens the hypothesis.

2. **Steps 2–3, part (A): correct.**
   - g' = e^{1/x}(1 − 1/x), so g falls on (0,1) and is smallest at x = 1, where g = e.
   - For x2 ≤ 1 the tightest condition is at T2, and it is necessary and sufficient on that window.

3. **Steps 4–5, part (B): correct.** H(1/kT_M − 1/kT2) ≤ ln(ckT2/ħA0), and the divisor is positive for T2 > T_M. The negative-logarithm case is also handled correctly.

4. **Step 6: correct.** Every member has Γ(T_M) = A0.

5. **Step 7: correct.**
   - The numerator is N(b) = L − (b_M − b)/b, and dF/db > 0 exactly when F > 1/b.
   - The text omits one check: whether F > kT at T2 implies the same at every lower T above T_M. It does, because dN/db = (b_M − b)/b² > 0.

6. **Numbers: reproduced.**
   - kT/ħ at 600 K = 7.856×10^13 s^-1, and the logarithm is 11.27.
   - 25.23 − 19.34 = 5.89 per eV, so H_max = 1.915 eV.
   - The 2.5 eV member has Γ = 2.46×10^15 s^-1, a ratio of 31.
   - The shift for a factor of 2 in c is 0.118 eV.
   - g(0.2) = 29.7, so A = 4.5×10^15 s^-1 at H = 0.1 eV.

7. **Dimensions and limits: correct.** The ħ → 0 divergence of H_max is only logarithmic.

**Defect 1: part (B) is a restatement**
- For T2 > T_M, "H > H_max" is algebraically identical to "Γ(T2) > ckT2/ħ".
- Likewise, (A) is identical to "Γ(T2) ≤ ckT2/ħ" for kT2 ≤ H, and ħA0 ≤ ckT_M is identical to Γ(T_M) ≤ ckT_M/ħ.
- The illustration shows this: it detects the violation by comparing the rate at 600 K with the Planckian rate.
- The "Weakest step" section concedes that a test "should compare actual rates near T2". That test needs neither (A) nor (B).
- No input links Arrhenius or Meyer-Neldel physics to the bound. The same cutoff follows for any rate ceiling R(T), by replacing ckT/ħ with R(T).
- The one consequence beyond a single-temperature evaluation is the minimum ħA ≤ ecH, from one line of calculus. It needs Arrhenius behavior to kT = H, which the author calls normally unreliable and excludes from the "usable statements".
- "A forced end to compensation series" is therefore stronger than what is shown. A common T2 is assumed, so a series can continue indefinitely if each member's Arrhenius window shrinks toward T_M as H grows. The body states this condition; the title does not.

**Defect 2: the Eyring check conflicts with the definition of Γ**
- The submission says Γ = k_f + k_b for two-state kinetics. Its Eyring check then treats one forward rate as Γ and concludes c ≥ 1/(2π) suffices.
- For a symmetric two-state mode, Γ = 2(kT/h)e^{-H/kT} ≤ kT/(πħ). As H/kT → 0 this requires c ≥ 1/π.
- With several exit channels, Γ is larger again.
- The check survives at c = 1 for the two-state case. However, the stated threshold is wrong for the quantity the hypothesis bounds.
- The harmonic check has the same slip. It should give ħΓ-prefactor ≤ H/π rather than H/(2π), which is still below eH.

**Defect 3: no check against existing relaxation bounds**
- The checks use only transition-state theory. Hod's bound τ ≥ ħ/(πT), with k = 1, corresponds to c = π, which would raise H_max by ln π/5.89 ≈ 0.19 eV.
- The disputed coefficient and reported counterexamples are not used to set c. With c unspecified, "would falsify the hypothesis" holds only for the author's c = 1 version. The author does say so.
- No compensation data are tested. A published Meyer-Neldel case with prefactors up to 10^21 Hz (arXiv:2007.02152) is the natural target.

**Extra assumptions, separate from the hypothesis**
- Constant A and H.
- Exact Meyer-Neldel rule with common A0 and T_M.
- A common Arrhenius limit T2 > T_M.
- A single exponential mode with Γ a true relaxation rate.
- The same phase throughout the window.
- H > 0, and kT2 ≤ H for (A).

All but H > 0 are declared explicitly; H > 0 is implied by kT2 ≤ H in (A) and by H ≥ 0 in step 5.

**Search**

I ran four searches:
- Planckian bound with Arrhenius prefactor and Meyer-Neldel rule.
- Planckian limit on activated rates with enthalpy-entropy compensation.
- Universal relaxation bounds (Hod; Nussinov and Chakrabarty).
- A prefactor bound e·H/ħ and a Meyer-Neldel maximum activation energy.

I found no source stating ħA ≤ ecH or the H_max cutoff. For arXiv:1409.1915, the closest match, I read only about the first third of the text. The later prefactor sections were not checked, so NOT FOUND is limited to that extent.

**Closest prior work**
- [Hartnoll and Mackenzie, Planckian Dissipation in Metals](https://arxiv.org/abs/2107.07802): source of the hypothesis.
- [Thermalization and possible quantum relaxation times in "classical" fluids](https://arxiv.org/pdf/1409.1915): semiclassical escape rates (k_BT/h)e^{-βΔE}. The search summary also reports a discussion of local Arrhenius fits and prefactors.
- [Hod, Universal Bound on Dynamical Relaxation Times](https://www.arxiv.org/abs/gr-qc/0611004)
- [Ropotenko, derivation of the relaxation bound](https://arxiv.org/pdf/0705.3625)
- [Planckian Bounds From Local Uncertainty Relations](https://arxiv.org/html/2502.10129v1)
- [Planckian bound on the local equilibration time](https://arxiv.org/html/2602.17638v1)
- [On Planckian limit for inelastic relaxation in metals](https://arxiv.org/pdf/2001.01393)
- [A counterexample to the conjectured Planckian bound on transport](https://arxiv.org/pdf/2109.00513)
- [Yelon, Movaghar and Branz, compensation law](https://link.aps.org/doi/10.1103/PhysRevB.46.12244)
- [Desplat and Kim, Meyer-Neldel prefactors up to 10^21 Hz](https://arxiv.org/pdf/2007.02152)
