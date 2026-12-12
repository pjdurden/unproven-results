# A counterflow superfluid stiffness that the gauge field cannot screen, set by the proton mass

- Hypothesis: #91 Metallic hydrogen is a superconducting superfluid ([file](../../hypotheses/091-metallic-hydrogen-is-a-superconducting-superfluid.md), [Lean](../../formal/H091.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [091-a-counterflow-superfluid-stiffness-that-the-gauge-field-cann-try2.lean](091-a-counterflow-superfluid-stiffness-that-the-gauge-field-cann-try2.lean)

## Result
Write a = eA for the vector potential and g_e = ∇θ_e, g_p = ∇θ_p for the phase gradients of the two condensates. Each condensate has its homogeneous Ginzburg–Landau equilibrium density ρ_i = max(0, −α_i/β_i) and London stiffness K_i = ρ_i/m_i. The electron carries charge −e and the proton carries +e, so the London kinetic energy of a uniform twist is

E(g_e, g_p, a) = (K_e/2)(g_e + a)² + (K_p/2)(g_p − a)².

**Result.** There is a metallic liquid state at P ≥ 1 Mbar and T > 0 with a stiffness k_s > 0 such that:

- for every pair of phase gradients and every vector potential, E ≥ (k_s/2)(g_e + g_p)²;
- for every pair of phase gradients, some vector potential makes this an equality.

So k_s is exactly the stiffness of the gauge-neutral mode θ_e + θ_p. A counterflow of electrons and protons always costs energy, and no magnetic vector potential can screen it. That is the defining property of a superfluid inside a charged superconductor. The proof produces k_s = K_eK_p/(K_e+K_p) = ρ_eρ_p/(ρ_e m_p + ρ_p m_e). This is smaller than the proton stiffness ρ_p/m_p, so the heavy protons control it. When ρ_e = ρ_p = ρ it equals ρ/(m_e + m_p), as if the superfluid were made of whole hydrogen atoms. The value of k_s and these remarks are not part of the Lean Result, which only claims that some k_s > 0 is a sharp lower bound.

## How it follows from the hypothesis
1. From the Hypothesis, take the state (P, T) at megabar pressure, liquid and metallic, where both species are condensed.
2. If a species is condensed and β > 0, then α < 0. Otherwise αρ + (β/2)ρ² ≥ 0 = f(0) for all ρ ≥ 0, so the empty state would be a minimiser (`neg_of_condensed`).
3. α < 0 gives ρ = −α/β > 0. Since m_e > 0 and m_p > m_e > 0, both stiffnesses K_e and K_p are strictly positive.
4. Algebraic identity (`london_ident`): E = (K_eK_p/(K_e+K_p))/2 · (g_e+g_p)² + ((K_e+K_p)/2)(a − a*)², where a* = (K_p g_p − K_e g_e)/(K_e+K_p). The opposite charges are what make the screened combination g_e + g_p.
5. The second term is nonnegative, which gives the lower bound (`london_lower`). Setting a = a* gives equality (`london_attain`). k_s > 0 because K_e > 0 and K_p > 0.

## Why the hypothesis is needed
Suppose either condensate is missing, for example the protons with α_p = 1. Then K_p = 0 and the field a = −g_e removes all the energy of any twist, even when g_e + g_p ≠ 0. That breaks the claimed lower bound (`needs`). In general a neutral superfluid mode exists exactly when both species condense at once. The converse is proved too (`reverse`): the Result implies the Hypothesis, because a positive unscreenable stiffness forces K_e > 0 and K_p > 0, hence α_e < 0 and α_p < 0, hence both species are condensed.

```lean
/-- Homogeneous GL equilibrium density: the minimiser of `glFree α β` on `ρ ≥ 0`. -/
def eqDensity (α β : ℝ) : ℝ := max 0 (-α / β)

/-- London phase stiffness of the electron condensate, `ρe / me`. -/
def stiffE (w : World) (P T : ℝ) : ℝ := eqDensity (w.αe P T) (w.βe P T) / w.me

/-- London phase stiffness of the proton condensate, `ρp / mp`. -/
def stiffP (w : World) (P T : ℝ) : ℝ := eqDensity (w.αp P T) (w.βp P T) / w.mp

/-- London kinetic energy of uniform phase gradients `ge`, `gp` in vector potential
    `a = eA`; electrons carry charge `-e`, protons `+e`. -/
def londonE (w : World) (P T ge gp a : ℝ) : ℝ :=
  stiffE w P T / 2 * (ge + a) ^ 2 + stiffP w P T / 2 * (gp - a) ^ 2

def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    ∃ ks : ℝ, 0 < ks ∧
      (∀ ge gp a : ℝ, ks / 2 * (ge + gp) ^ 2 ≤ londonE w P T ge gp a) ∧
      (∀ ge gp : ℝ, ∃ a : ℝ, londonE w P T ge gp a = ks / 2 * (ge + gp) ^ 2)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The Lean `Result` only says that some k_s > 0 exists that is a sharp lower bound on the two-component London energy for the neutral combination g_e + g_p. The English headline, "set by the proton mass", claims more than that. So do the formula k_s = K_eK_p/(K_e+K_p) and the "whole hydrogen atoms" picture. The body admits these are not part of `Result`, but the headline still promises them. Also, `me_lt_mp` and the actual mass values never enter `Result`, so nothing in it is "controlled by the heavy protons". Calling this "the defining property of a superfluid inside a charged superconductor" goes further than a bound on a static energy density. Given the over-claim, the answer is NO.
- **FROM_WILD.** What makes `Result` true is completing the square, `london_ident`. That is a standard identity for any two oppositely charged condensates with K_e, K_p > 0. The wild part of the hypothesis is liquid metallic hydrogen at ≥ 1 Mbar. Here it is decorative: `isLiquid` and `isMetal` are free, uninterpreted predicates, and the proof just copies them into `Result`. The "≥ 1e11 Pa, T > 0" conditions are carried along the same way. The only part the proof really uses is "both species condensed", which via the GL model just means α_e, α_p < 0. That is a modelling assumption giving positive stiffnesses, not physics specific to hydrogen. The `reverse` direction only shows that `Result` restates the condensation assumption in different variables. Nothing about hydrogen, pressure, or the liquid state is derived. The headline "magnetic field turns a superconductor into a superfluid" is never touched.
- **NOVELTY.** This is the textbook neutral mode of a two-component London superconductor. Babaev (cond-mat/0201488) splits the free energy into a charged mode coupled to A and a neutral mode that A cannot screen. He gives the neutral stiffness as (|Ψ1|²/m1)(|Ψ2|²/m2)/(|Ψ1|²/m1 + |Ψ2|²/m2), which is exactly this k_s. The same decomposition is the basis of Babaev–Sudbø–Ashcroft, Nature 431, 666 (2004), and of the U(1)×U(1) "metallic superfluid" papers.
- Search: one standard web query on Babaev/Sudbø/Ashcroft neutral-mode stiffness.

Sources:
- [Babaev, cond-mat/0201488](https://arxiv.org/pdf/cond-mat/0201488)
- [cond-mat/0201547v2](https://www.arxiv.org/pdf/cond-mat/0201547v2)
- [cond-mat/0411681](https://arxiv.org/pdf/cond-mat/0411681)
- [arXiv:1006.3311 ,  U(1)×U(1) lattice London superconductor: metallic superfluid](https://arxiv.org/pdf/1006.3311)
- [cond-mat/0507605](https://web3.arxiv.org/pdf/cond-mat/0507605)
- [cond-mat/0410408 (BSA)](https://arxiv.org/abs/cond-mat/0410408)
