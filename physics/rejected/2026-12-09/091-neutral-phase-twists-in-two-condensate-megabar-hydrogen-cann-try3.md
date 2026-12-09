# Neutral phase twists in two-condensate megabar hydrogen cannot be screened by any vector potential

- Hypothesis: #91 Metallic hydrogen is a superconducting superfluid ([file](../../hypotheses/091-metallic-hydrogen-is-a-superconducting-superfluid.md), [Lean](../../formal/H091.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [091-neutral-phase-twists-in-two-condensate-megabar-hydrogen-cann-try3.lean](091-neutral-phase-twists-in-two-condensate-megabar-hydrogen-cann-try3.lean)

## Result

Take any world that satisfies the hypothesis. At some megabar state (P ≥ 10¹¹ Pa, T > 0) there are condensate densities ρe, ρp ≥ 0 that minimise the total Ginzburg–Landau free energy over all nonnegative densities. Define the London weights ae = ρe/me and ap = ρp/mp, and the neutral stiffness K = ae·ap/(ae+ap). Then:

1. K > 0.
2. Take any uniform phase gradients ge (electron, charge −e) and gp (proton, charge +e) and any uniform vector potential a. The current energy is
   E = (ae/2)(ge − a)² + (ap/2)(gp + a)².
   It is always at least (K/2)(ge + gp)².
3. Some value of a reaches that bound.

A vector potential can absorb the charged combination of the phase gradients, but it cannot absorb the neutral combination ge + gp. After E is minimised over a, the energy left is exactly (K/2)(ge + gp)². This is strictly positive whenever ge + gp ≠ 0. So the equilibrium carries a gauge-neutral superflow with finite positive stiffness, and no magnetic field can screen it. This is the superfluid half of a "superconducting superfluid". Its stiffness is the harmonic combination of the two London weights.

## How it follows from the hypothesis

1. `alpha_neg`: suppose a species is condensed in the sense of `GLCondensed` and β > 0. Then α < 0. If α were ≥ 0, every σ ≥ 0 would give glFree(σ) ≥ 0 = glFree(0). Then ρ = 0 would be a minimiser, which contradicts `GLCondensed`.
2. `gl_min`: for β > 0, ρ* = −α/β minimises glFree over all reals. Write α = kβ. Then glFree(σ) − glFree(−k) = (β/2)(σ + k)² ≥ 0.
3. The hypothesis gives a megabar state where both species are condensed. Steps 1 and 2 then give equilibrium densities ρe = −αe/βe > 0 and ρp = −αp/βp > 0. The two homogeneous free energies are separate, so these densities together minimise `twoFree`.
4. We have me > 0, and me < mp gives mp > 0. So both London weights are positive, and K > 0 (`stiff_pos`).
5. `twist_lower`: K(ae+ap) = ae·ap gives the identity
   (ae+ap)(E − (K/2)(ge+gp)²) = (ae(ge−a) − ap(gp+a))²/2 ≥ 0.
   Since ae + ap > 0, E ≥ (K/2)(ge+gp)².
6. `twist_attained`: write ge + gp = u(ae+ap) and choose a = ge − ap·u. Then the two current terms balance and E = ae·ap(ae+ap)u²/2 = (K/2)(ge+gp)².

## Why the hypothesis is needed

Take a world where neither species condenses: αe = αp = 1 and βe = βp = 1, with the liquid and metal predicates true everywhere. Comparing with the point (0, 0), any equilibrium on the quadrant must satisfy ρe + ρe²/2 + ρp + ρp²/2 ≤ 0. That forces ρe = 0, so ae = 0 and K = 0, and the strict positivity of the neutral stiffness fails. K also vanishes when only one species condenses, because it is zero whenever either London weight is zero. A neutral superflow that cannot be screened needs both oppositely charged condensates to exist at the same time.

```lean
/-- Total homogeneous GL free energy of the electron and proton condensates at (P, T). -/
def twoFree (w : World) (P T ρe ρp : ℝ) : ℝ :=
  glFree (w.αe P T) (w.βe P T) ρe + glFree (w.αp P T) (w.βp P T) ρp

/-- Kinetic (London) energy of uniform phase gradients `ge`, `gp` of the electron
    (charge −e) and proton (charge +e) condensates with London weights `ae`, `ap`,
    in a uniform vector potential `a` (units with e = 1). -/
def twist (ae ap ge gp a : ℝ) : ℝ :=
  ae / 2 * (ge - a) ^ 2 + ap / 2 * (gp + a) ^ 2

/-- Stiffness of the gauge-neutral phase mode: harmonic combination of the weights. -/
def neutralStiffness (ae ap : ℝ) : ℝ := ae * ap / (ae + ap)

def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧
    ∃ ρe ρp : ℝ, 0 ≤ ρe ∧ 0 ≤ ρp ∧
      (∀ σe σp : ℝ, 0 ≤ σe → 0 ≤ σp → twoFree w P T ρe ρp ≤ twoFree w P T σe σp) ∧
      0 < neutralStiffness (ρe / w.me) (ρp / w.mp) ∧
      ∀ ge gp : ℝ,
        (∀ a : ℝ, neutralStiffness (ρe / w.me) (ρp / w.mp) / 2 * (ge + gp) ^ 2
            ≤ twist (ρe / w.me) (ρp / w.mp) ge gp a) ∧
        ∃ a : ℝ, twist (ρe / w.me) (ρp / w.mp) ge gp a
            = neutralStiffness (ρe / w.me) (ρp / w.mp) / 2 * (ge + gp) ^ 2
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English follows Result closely. It says equilibrium densities exist at a megabar state with T > 0. It says K > 0, that the lower bound E ≥ (K/2)(ge+gp)² holds for every a, and that some a reaches it. These are exactly the conjuncts in Result. Two things are overstated, though neither is false about the formal statement. First, Result only covers uniform gradients and a uniform vector potential, so "no magnetic field can screen it" claims more than a statement with only constant a can show. Second, calling this "the superfluid half" is commentary, and Result says nothing about it. Also, "megabar", `isLiquid` and `isMetal` play no part in Result. Liquid and metal are carried through the hypothesis but never used.
- **From the wild part.** The only thing the hypothesis supplies is that both GL α coefficients are negative at some (P, T). After that, everything is standard: minimising a quadratic GL energy, and an algebraic identity that completes the square in a, (ae+ap)(E − K/2·(ge+gp)²) = (ae(ge−a) − ap(gp+a))²/2. That identity holds for any positive weights. The two facts that a gauge field cannot absorb the gauge-neutral phase combination and that the neutral mode's stiffness is the "reduced" harmonic combination ae·ap/(ae+ap) are textbook properties of any two-component charged GL model with opposite charges. They come from the model, not from anything about hydrogen. The "why needed" section only shows that K = 0 unless both species condense, which is just the hypothesis restated. In effect this is a special case of the general two-component U(1)×U(1) gauge-theory decomposition, wrapped around a hypothesis that only matters at one step. It also says nothing new about metallic hydrogen.
- **Novelty.** This is the central point of Babaev, Sudbø and Ashcroft. They separate the model into a charged mode that couples to A and neutral phase-difference modes that do not, and they describe the neutral mode as dissipationless co-flow of electrons and protons. Babaev's earlier work gives the neutral mode's stiffness as a reduced-mass-like combination of the two stiffnesses. A later numerical study reports dissipationless co-flow alongside resistive counter-flow.
- **Search done:** one standard web search, "Babaev two-component superconductor neutral mode phase stiffness electrons protons metallic hydrogen not screened by vector potential". The search summary hedged on the exact Babaev stiffness formula, and I didn't open the PDFs to check it. The KNOWN verdict doesn't depend on that, because the formula is the standard harmonic combination of two London weights.
- **Verdict:** not worth keeping. The result is correct but trivial and already known, and it doesn't rest on the wild claim.

Sources:
- [Babaev, Sudbø, Ashcroft, cond-mat/0410408 (abs)](https://arxiv.org/abs/cond-mat/0410408)
- [cond-mat/0410408 PDF](https://pdf.arxiv.org/pdf/cond-mat/0410408)
- [Babaev, cond-mat/0201488](https://arxiv.org/pdf/cond-mat/0201488)
- [Observation of a metallic superfluid in a numerical experiment, cond-mat/0508286](https://arxiv.org/pdf/cond-mat/0508286)
- [Observability of a projected new state of matter: a metallic superfluid, cond-mat/0507605](https://arxiv.org/pdf/cond-mat/0507605)
- [Violation of the London law and Onsager–Feynman quantization in multicomponent superconductors (APS 2008)](https://meetings-archive.aps.org/mar/2008/l40/6)
- [arXiv 0706.2411](https://br.arxiv.org/pdf/0706.2411)
