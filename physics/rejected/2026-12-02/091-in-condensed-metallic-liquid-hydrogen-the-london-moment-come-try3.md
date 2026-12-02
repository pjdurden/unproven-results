# In condensed metallic liquid hydrogen the London moment comes from an effective mass strictly between −m_p and m_e, not the electron mass

- Hypothesis: #91 Metallic hydrogen is a superconducting superfluid ([file](../../hypotheses/091-metallic-hydrogen-is-a-superconducting-superfluid.md), [Lean](../../formal/H091.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [091-in-condensed-metallic-liquid-hydrogen-the-london-moment-come-try3.lean](091-in-condensed-metallic-liquid-hydrogen-the-london-moment-come-try3.lean)

## Result
When an ordinary superconductor rotates at angular velocity ω, it produces a uniform magnetic field B = 2mω/e, called the London moment. The mass m in that formula is the bare electron mass. This is why London-moment experiments are used to measure the Cooper-pair mass.

Under the hypothesis, there is a state with pressure of at least 1 Mbar and positive temperature where this no longer holds. The rotating sample still settles on a single field, which is the unique minimiser of the London rotational mismatch energy. That field has the form B = 2m*ω/e, and the effective mass m* satisfies

  −m_p < m* < m_e.

So the measured mass is strictly below the electron mass. It may be zero or negative, which means the field can point against the rotation. It can never reach the proton value −m_p. The reason is that the electron condensate wants B = 2m_eω/e while the proton condensate, having opposite charge, wants B = −2m_pω/e. In the London rotational mismatch energy this conflict can only be settled by a weighted compromise. The weights are the phase stiffnesses k_i = ρ_i/m_i.

## How it follows from the hypothesis
1. `condensed_neg`: if β > 0 and a condensate is GL-condensed, then α < 0. If α ≥ 0, then f(σ) = ασ + (β/2)σ² ≥ 0 = f(0) for every σ ≥ 0, so ρ = 0 would be the minimiser.
2. `eqDensity_pos`: if α < 0 and β > 0, the equilibrium density max(0, −α/β) is strictly positive.
3. The hypothesis gives a state (P ≥ 10¹¹ Pa, T > 0) where both electrons and protons are condensed. Since m_p > m_e > 0, both stiffnesses are strictly positive there: k_e = ρ_e/m_e > 0 and k_p = ρ_p/m_p > 0.
4. A rigidly rotating condensate of charge q_i with no vortices needs curl v_i = −q_iB/m_i to equal 2ω. In units where e = 1 and 2ω = 1, the bulk mismatch energy is E(x) = k_e(x − m_e)² + k_p(x + m_p)², where x = m* = eB/(2ω).
5. `key`: let x₀ be defined by x₀(k_e + k_p) = k_e m_e − k_p m_p. Then E(y) − E(x₀) = (k_e + k_p)(y − x₀)² exactly. This is a `linear_combination` of the defining equation, and it shows x₀ is the unique strict minimiser.
6. `key`, continued: x₀ < m_e holds exactly when k_p(m_e + m_p) > 0. x₀ > −m_p holds exactly when k_e(m_e + m_p) > 0. Both hold by step 3. In the Lean proof each is shown by contradiction, by multiplying with k_e + k_p > 0.

## Why the hypothesis is needed
Take a world where the electrons condense (α_e = −1) but the protons do not (α_p = +1). This is an ordinary electron superconductor. Then ρ_p = 0, so k_p = 0 and E(x) = k_e(x − m_e)². Its minimum is at exactly x = m_e, where E = 0. So no candidate x < m_e can be a strict minimiser, because E(x) ≥ 0 = E(m_e). The result fails.

The strict shift of the London mass away from m_e comes only from the proton condensate. That is the new and untested part of the claim. The mass ratio m_p > m_e enters through k_p = ρ_p/m_p and through the endpoint −m_p.

```lean
/-- Equilibrium GL density of one condensate: the minimiser of `glFree` on `ρ ≥ 0`. -/
def eqDensity (α β : ℝ) : ℝ := max 0 (-α / β)

/-- London phase stiffness `ρ/m` of the electron condensate at `(P, T)`. -/
def stiffE (w : World) (P T : ℝ) : ℝ := eqDensity (w.αe P T) (w.βe P T) / w.me

/-- London phase stiffness `ρ/m` of the proton condensate at `(P, T)`. -/
def stiffP (w : World) (P T : ℝ) : ℝ := eqDensity (w.αp P T) (w.βp P T) / w.mp

/-- Bulk London mismatch energy of a body rotating at angular velocity `ω`, as a function of
    `x = e B / (2 ω)` (the effective London mass). The electron condensate (charge −e) is
    matched at `x = me`, the proton condensate (charge +e) at `x = -mp`. -/
def rotE (ke kp me mp x : ℝ) : ℝ := ke * (x - me) ^ 2 + kp * (x + mp) ^ 2

/-- At some megabar, positive-temperature state, the rotating body has a unique
    energy-minimising London field `B = 2 m* ω / e`, and its effective mass `m*` lies strictly
    between `-mp` and `me`: it is never the bare electron mass. -/
def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧
    ∃ x : ℝ, -w.mp < x ∧ x < w.me ∧ ∀ y : ℝ, y ≠ x →
      rotE (stiffE w P T) (stiffP w P T) w.me w.mp x <
        rotE (stiffE w P T) (stiffP w P T) w.me w.mp y
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The Lean `Result` is close to the English, but the English claims more than `Result` says:
  - The headline says the effect holds "in condensed metallic liquid hydrogen". `Result` only states that some (P ≥ 10¹¹ Pa, T > 0) exists with an interior strict minimiser. It does not say that state is liquid, metallic or condensed. The proof gets there through the hypothesis's state, but the statement itself loses that link.
  - The English treats "the rotating sample settles on a single field B = 2m*ω/e" as physics. In Lean, `rotE` is a quadratic chosen by the authors. It is not derived from GL or London electrodynamics.
  - The English stresses that m* "may be zero or negative", which `Result` does not state.
  - The rotation model is also suspect. For a neutral electron–proton fluid, the full Babaev–Ashcroft analysis (below) involves both co-flow and counter-flow modes and surface currents, not a bulk quadratic mismatch energy.
  - Since I'm unsure here, the rule says NO.
- **FROM_WILD.** The result is just this fact: a weighted average of two distinct points, with both weights strictly positive, lies strictly between them and is the unique minimiser of the weighted sum of squared distances.
  - The only thing the hypothesis supplies is k_e > 0 and k_p > 0.
  - The wild content goes unused. `isLiquid` and `isMetal` never appear in the proof. Megabar pressure is a decorative bound. The proton mass ratio enters only as the endpoint.
  - So the Result is elementary algebra on top of a modelling choice (`rotE`), with the hypothesis instantiated as "two positive weights".
  - The "why the hypothesis is needed" counterexample only shows that a zero weight gives an endpoint. That is trivial.
- **NOVELTY.** Babaev & Ashcroft, "Violation of the London law and Onsager–Feynman quantization in multicomponent superconductors", Nature Physics 3, 530 (2007), arXiv:0706.2411. It studies rotating two-component electron–proton liquid metallic hydrogen. It shows the London field departs from the bare-electron-mass value B = 2mω/e, with a density/mass-weighted combination of the two condensates, and proposes this as an experimental probe. That covers the qualitative content of this Result, and in a more careful form.
- **Verdict:** not worth keeping.
- **Search:** "London moment two-component superconductor metallic hydrogen electron proton condensate rotation".

Sources:
- [arXiv:0706.2411 ,  Violation of the London law and Onsager–Feynman quantization in multicomponent superconductors](https://arxiv.org/pdf/0706.2411)
- [APS March Meeting 2008 abstract](https://meetings-archive.aps.org/mar/2008/l40/6)
- [arXiv:cond-mat/0410408 ,  Babaev, Sudbø, Ashcroft](https://pdf.arxiv.org/pdf/cond-mat/0410408)
- [arXiv:cond-mat/0508286 ,  Observation of a metallic superfluid in a numerical experiment](https://arxiv.org/pdf/cond-mat/0508286)
