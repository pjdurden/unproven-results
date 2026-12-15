# In some megabar liquid metal state, hydrogen's largest charge-free mass supercurrent is positive and at most (me + mp)/(2e) times its largest electric supercurrent

- Hypothesis: #91 Metallic hydrogen is a superconducting superfluid ([file](../../hypotheses/091-metallic-hydrogen-is-a-superconducting-superfluid.md), [Lean](../../formal/H091.lean))
- Date: 2026-12-15
- Status: REJECTED
- Lean: [091-in-some-megabar-liquid-metal-state-hydrogen-s-largest-charge-try2.lean](091-in-some-megabar-liquid-metal-state-hydrogen-s-largest-charge-try2.lean)

## Result

**Claim.** If the hypothesis holds, there is a metallic liquid state of hydrogen at P ≥ 1 Mbar and T > 0 with these properties:

1. **It carries mass without friction and without electric current.** The largest such mass current density M exists and is strictly positive.
2. **M has a ceiling that contains no material parameters.** If Q is the largest electric supercurrent density of the same state, then M ≤ (me + mp)/(2e) · Q. The Ginzburg-Landau coefficients, the densities, P and T all drop out of the ratio. Numerically, the ceiling is about 5.2 micrograms of hydrogen per coulomb.
3. **The charge-free flow fails at a fixed depletion.** In every flow that reaches M, at least one species has exactly 2/3 of its rest condensate density.
4. **The ceiling is reached only in a balanced case.** M equals the ceiling exactly when both species are at 2/3 of their rest densities in that flow.

So a purely electrical measurement (Q) bounds a purely mechanical one (M).

**Model.**
- The free energy is the one in the hypothesis.
- Pairs of mass 2m moving at velocity v add the kinetic energy (1/2)(2m)v² per pair. Each condensate takes the density that minimises its energy at the given velocity.
- Electron pairs carry charge -2e and proton pairs +2e. In the Lean code e = 1.
- The flow is uniform. This describes a wire thin compared with the magnetic penetration depth, with no drag between the species.
- "Largest" means largest among these uniform equilibrium flows. Their dynamical stability is not addressed.

The 2/3 depletion at the critical current of a single thin superconductor is textbook Ginzburg-Landau theory. The result here concerns two oppositely charged condensates: the charge-free channel, its ceiling relative to the electric channel, and the test for reaching the ceiling.

## How it follows from the hypothesis

1. **Condensation fixes the signs** (`alpha_neg`). Each species is condensed and β > 0, so αe < 0 and αp < 0.
2. **Density under flow** (`flow_eq`, `flow_of_eq`). A nonzero condensate moving at v has βρ = -α - mv². Conversely, any ρ ≥ 0 that solves this equation is the equilibrium density.
3. **Each species has a largest pair current** (`species`). Define u > 0 by 3mu² = -α, and J by βJ = 2mu³. Then β(J - ρv) = m(v - u)²(v + 2u) ≥ 0 for forward flow, so ρv ≤ J.
4. **Every smaller current is available** (`species`). By the intermediate value theorem, each current between 0 and J is carried at some velocity in [0, u].
5. **The maximum is reached only at 2/3 density** (`species`). Equality in step 3 forces v = u, which is the same as ρ = (2/3)n, where n is the rest density.
6. **Charge-free flow locks the species together** (`charge_zero`, `mass_neutral`). Zero electric current forces equal pair currents j. The mass current is then 2(me + mp)j.
7. **The weaker species sets M.** By steps 3 and 4, the largest common j is min(Je, Jp), so M = 2(me + mp)min(Je, Jp). This is positive only because both species are condensed.
8. **Counterflow sets Q.** Driving the species in opposite directions adds their electric currents, so Q = 2(Je + Jp).
9. **Compare.** The minimum of two numbers is at most their average, which gives M ≤ (me + mp)Q/2. Equality holds exactly when Je = Jp.
10. **Read off the densities.** At M, the species with the smaller J is at its own maximum, so step 5 puts it at 2/3. Both are at 2/3 exactly when Je = Jp, which is the equality case of step 9.

## Why the hypothesis is needed

With only one condensate, every moving pair carries charge, so a charge-free flow carries no mass and M = 0.

- `needs` gives a world that is liquid and metallic at all pressures and temperatures, with condensed electrons but uncondensed protons. The result fails there. An ordinary electronic superconductor is therefore not enough.
- `reverse` proves the converse. If the result holds, some megabar metallic liquid state has both species condensed. Within this model, a charge-free mass supercurrent is therefore a signature of the claimed state.

```lean
/-- `ρ` is the equilibrium density of a condensate whose pairs (mass `2 m`) all move at
    velocity `v`: it minimises the GL free energy plus the kinetic energy
    `(1/2) (2 m) v² ρ` over all densities `≥ 0`. -/
def FlowDensity (α β m v ρ : ℝ) : Prop :=
  0 ≤ ρ ∧ ∀ σ : ℝ, 0 ≤ σ →
    glFree α β ρ + m * v ^ 2 * ρ ≤ glFree α β σ + m * v ^ 2 * σ

/-- A uniform flow at pressure `P` and temperature `T`: electron pairs move at `ve` with
    density `ρe`, proton pairs move at `vp` with density `ρp`, both in equilibrium. -/
def IsFlow (w : World) (P T ve vp ρe ρp : ℝ) : Prop :=
  FlowDensity (w.αe P T) (w.βe P T) w.me ve ρe ∧
    FlowDensity (w.αp P T) (w.βp P T) w.mp vp ρp

/-- Electric current density (unit `e = 1`): proton pairs carry `+2`, electron pairs `-2`. -/
def chargeCurrent (ve vp ρe ρp : ℝ) : ℝ := 2 * (ρp * vp - ρe * ve)

/-- Mass current density: pairs have masses `2 me` and `2 mp`. -/
def massCurrent (w : World) (ve vp ρe ρp : ℝ) : ℝ :=
  2 * w.me * (ρe * ve) + 2 * w.mp * (ρp * vp)

/-- Mass currents that can flow with zero electric current. -/
def neutralMassCurrents (w : World) (P T : ℝ) : Set ℝ :=
  {J | ∃ ve vp ρe ρp : ℝ, IsFlow w P T ve vp ρe ρp ∧
    chargeCurrent ve vp ρe ρp = 0 ∧ J = massCurrent w ve vp ρe ρp}

/-- Electric currents that can flow. -/
def chargeCurrents (w : World) (P T : ℝ) : Set ℝ :=
  {I | ∃ ve vp ρe ρp : ℝ, IsFlow w P T ve vp ρe ρp ∧
    I = chargeCurrent ve vp ρe ρp}

/-- Some megabar metallic liquid state has a positive largest charge-free mass current `M`
    and a largest electric current `Q` with `M ≤ (me + mp) / 2 * Q` (unit `e = 1`).
    In every flow reaching `M`, at least one species has exactly 2/3 of its rest density,
    and the bound is an equality exactly when both species do. -/
def Result (w : World) : Prop :=
  ∃ P T M Q : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    0 < M ∧
    IsGreatest (neutralMassCurrents w P T) M ∧
    IsGreatest (chargeCurrents w P T) Q ∧
    M ≤ (w.me + w.mp) / 2 * Q ∧
    ∀ ve vp ρe ρp n₁ n₂ : ℝ,
      IsFlow w P T ve vp ρe ρp → IsFlow w P T 0 0 n₁ n₂ →
      chargeCurrent ve vp ρe ρp = 0 → massCurrent w ve vp ρe ρp = M →
        (ρe = 2 / 3 * n₁ ∨ ρp = 2 / 3 * n₂) ∧
        (M = (w.me + w.mp) / 2 * Q ↔ (ρe = 2 / 3 * n₁ ∧ ρp = 2 / 3 * n₂))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**Verdict: not worth keeping as a consequence of the wild hypothesis.** The bound is tidy and may be unpublished, but it is a property of the model. The only part that needs the hypothesis restates it.

**MATCH**
- The headline and points 1–4 correspond to the clauses of Result: a liquid metallic state at P ≥ 10¹¹ Pa and T > 0, M > 0, both maxima attained, M ≤ (me+mp)/2 · Q with e = 1, the 2/3 clause, and the equality condition.
- Restoring e gives (me+mp)/(2e) ≈ 5.2 µg/C, as stated.
- The English discloses that "largest" means largest among uniform equilibrium flows, with no drag and no stability analysis. The headline alone omits this and should say "in a two-component GL model".
- "Without friction" and "the flow fails" are interpretation. Lean encodes neither dissipation nor instability.
- In Lean, me and mp are arbitrary masses with 0 < me < mp, so nothing is specific to hydrogen.

**FROM_WILD**
- **The bound does not need the hypothesis.** It is min(Je, Jp) ≤ (Je+Jp)/2 after substituting M = 2(me+mp)·min(Je, Jp) and Q = 2(Je+Jp). This holds in every World at every P and T, whether or not anything is condensed.
    - With one condensate, M = 0 and Q > 0, so the bound is trivially true.
    - With no condensate, both are 0.
- **The 2/3 and equality clauses also survive without it.**
    - With only electrons condensed, the proton density and its rest value are both 0, so ρp = (2/3)n₂ holds. Both sides of the equality test are false, so the "iff" holds.
    - With no condensate, every density is 0 and both clauses hold trivially.
- **Only M > 0 uses double condensation.** Given a megabar metallic liquid state, M > 0 says exactly that both species are condensed. The author's own `reverse` theorem shows that Result implies the hypothesis, so this clause is an equivalent restatement. `needs` fails only because M > 0 fails, so it does not show that the ceiling depends on the wild claim.
- **M > 0 is also the original proposal.** A charge-free co-flow of electron and proton condensates is the "superfluid" half of the claimed superconducting superfluid.
- **The rest comes from modelling choices:** decoupled GL energies, equal and opposite pair charges, no drag, and the textbook 2/3 depairing result applied to each species.

**NOVELTY**
- I ran four searches and one page fetch. They covered critical currents and depairing in liquid metallic hydrogen, the neutral and charged modes, two-component GL critical velocity with 2/3 density, and the explicit (me+mp)/(2e) bound.
- I found no source stating the ratio bound or its equality condition. I worked from search summaries and one abstract page, not full papers, so this is not proof of absence.
- Known ingredients and related work:
    - https://arxiv.org/abs/cond-mat/0410408: the original proposal. The search summary describes an electrically neutral, dissipationless mode of co-moving electrons and protons.
    - https://arxiv.org/pdf/cond-mat/0507605: co-directed currents carry mass but no charge, and counter-directed currents form the superconducting mode. This is the same split used for M and Q.
    - https://arxiv.org/pdf/1307.1575: two-component GL theory of liquid metallic hydrogen.
    - https://arxiv.org/pdf/1510.01982 and https://arxiv.org/pdf/2411.01972: critical velocities and flow instabilities in two-component superfluids. These are the stability effects the result leaves out, and they could lower the true maxima.
- Even if unpublished, the bound is a short corollary of the known co-flow/counterflow split plus the standard single-condensate depairing current.
