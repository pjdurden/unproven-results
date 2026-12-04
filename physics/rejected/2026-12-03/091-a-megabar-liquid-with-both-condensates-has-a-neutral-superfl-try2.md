# A megabar liquid with both condensates has a neutral superfluid stiffness that no vector potential can screen

- Hypothesis: #91 Metallic hydrogen is a superconducting superfluid ([file](../../hypotheses/091-metallic-hydrogen-is-a-superconducting-superfluid.md), [Lean](../../formal/H091.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [091-a-megabar-liquid-with-both-condensates-has-a-neutral-superfl-try2.lean](091-a-megabar-liquid-with-both-condensates-has-a-neutral-superfl-try2.lean)

## Result
Suppose the hypothesis holds. Then there is a state at pressure of at least 1 Mbar and positive temperature with the following properties:
- hydrogen is a metallic liquid;
- the electron and proton densities are both positive, and each one globally minimises its own GL free energy;
- the London phase-gradient energy has a strictly positive lower bound K (ue + up)². Here ue and up are the electron and proton phase gradients and a is the shared vector potential. The bound holds for every choice of ue, up and a.

The London energy is (ρe/me)(ue + a)² + (ρp/mp)(up − a)². Electrons carry charge −1 and protons carry +1, with ħ = e = 1.

The combination ue + up does not depend on the gauge. Its stiffness K is strictly smaller than both of the separate stiffnesses ρe/me and ρp/mp. No choice of magnetic vector potential can remove the cost of twisting this combination. So the system contains a neutral superfluid mode whose stiffness is the "series" combination of electron and proton stiffnesses, K = (ρe/me)(ρp/mp)/(ρe/me + ρp/mp).

## How it follows from the hypothesis
1. `alpha_neg`: for f(ρ) = αρ + (β/2)ρ² with β > 0, if ρ = 0 does not minimise f on ρ ≥ 0, then α < 0. Otherwise f(σ) ≥ 0 = f(0) for every σ ≥ 0.
2. `gl_min_at`: if α < 0, then r = −α/β ≥ 0 minimises f globally on σ ≥ 0, because f(σ) − f(r) = (β/2)(σ − r)². The hypothesis gives condensation of both species, so ρe = −αe/βe > 0 and ρp = −αp/βp > 0 are both equilibrium densities.
3. With mp > me > 0, both stiffnesses c = ρe/me and d = ρp/mp are positive.
4. `stiff`: for c, d > 0 and every x and y, the identity (c + d)(cx² + dy²) − cd(x + y)² = (cx − dy)² gives (cd/(c+d))(x + y)² ≤ cx² + dy².
5. `london_bound`: set x = ue + a and y = up − a. Then x + y = ue + up, and the vector potential drops out of the left-hand side. So the bound holds uniformly in a.
6. `K_pos`, `K_lt_c`, `K_lt_d`: K = cd/(c+d) satisfies 0 < K < c and K < d.

## Why the hypothesis is needed
The stiffness K only appears because both condensates are present. Suppose only one species has a positive density, say ρp = 0. Choosing a = −ue removes the whole London energy while ue + up stays nonzero, so no K > 0 exists. The megabar, liquid and metallic clauses also come only from the hypothesis. `needs` uses a world where hydrogen is never liquid, and there the Result fails.

```lean
/-- London phase-gradient energy density of the two condensates (ħ = e = 1):
    electrons (charge −1) with phase gradient `ue`, protons (charge +1) with
    phase gradient `up`, both coupled to the shared vector potential `a`. -/
def londonEnergy (w : World) (ρe ρp ue up a : ℝ) : ℝ :=
  ρe / w.me * (ue + a) ^ 2 + ρp / w.mp * (up - a) ^ 2

/-- `ρ` is an equilibrium (global GL minimiser on `ρ ≥ 0`) density. -/
def IsGLMin (α β ρ : ℝ) : Prop :=
  0 ≤ ρ ∧ ∀ σ : ℝ, 0 ≤ σ → glFree α β ρ ≤ glFree α β σ

def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    ∃ ρe ρp : ℝ, 0 < ρe ∧ 0 < ρp ∧
      IsGLMin (w.αe P T) (w.βe P T) ρe ∧ IsGLMin (w.αp P T) (w.βp P T) ρp ∧
      ∃ K : ℝ, 0 < K ∧ K < ρe / w.me ∧ K < ρp / w.mp ∧
        ∀ ue up a : ℝ, K * (ue + up) ^ 2 ≤ londonEnergy w ρe ρp ue up a
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH.** The Result only says that some K exists with 0 < K < ρe/me, K < ρp/mp, and K(ue+up)² ≤ London energy for every ue, up and a. The English says more than that. It says the stiffness is exactly the series value K = (ρe/me)(ρp/mp)/(ρe/me+ρp/mp). It also says ρe = −αe/βe, while the Result only asks for some GL minimiser. And it says there is a "neutral superfluid mode" in the system, which is physics read into a scalar inequality. The bullet-list summary is close to the Result, but the extra claims make the English stronger than the formal statement.

**FROM_WILD.** The working content is plain algebra. The identity (c+d)(cx²+dy²) − cd(x+y)² = (cx−dy)² does all the work, and the a-dependence drops out once you substitute x = ue+a, y = up−a. All the bound needs is c, d > 0, and that follows from basic GL theory: if ρ = 0 is not the minimum then α < 0, so ρ = −α/β > 0. The megabar, liquid and metallic clauses pass straight from hypothesis to result without being used. The `needs` witness kills `isLiquid`, so it is a decorative dependence. The wild part of the claim is that real hydrogen actually reaches this state, and that is never used. What is shown is "any two oppositely charged condensates sharing one gauge field have a gauge-invariant co-flow stiffness." That is a fact about the model, not about the hypothesis.

**NOVELTY.** This is the standard split into a charged mode and a neutral mode that Babaev, Sudbø and Ashcroft introduced for two-component superconductors. The neutral term is the co-flow (∇φe+∇φp)² term with the series-combined stiffness, and it does not couple to A. It appears in the source paper itself and in later work on liquid metallic hydrogen (LMH) and the "metallic superfluid":
- https://arxiv.org/abs/cond-mat/0410408 (the source paper; the free-energy split into a neutral co-flow term decoupled from A and a charged term)
- https://arxiv.org/pdf/cond-mat/0507605 (Babaev, Sudbø, Ashcroft: the neutral superfluid mode does not couple to a magnetic field)
- https://arxiv.org/pdf/cond-mat/0508286 (the "metallic superfluid" Monte Carlo study: dissipationless co-flow)
- https://arxiv.org/pdf/1006.3311 (the neutral mode as a gauge-invariant combination of phase gradients decoupled from A)
- https://arxiv.org/pdf/0706.2411 (London-law violation in multicomponent superconductors)

Search used: "Babaev two-component superconductor metallic hydrogen neutral superfluid mode charged mode separation London free energy".

**Verdict:** not worth keeping. The result restates a textbook-level algebraic fact about the model that has been known since 2002–2005, and the hypothesis is used only decoratively.

Sources:
- [arXiv cond-mat/0410408](https://arxiv.org/abs/cond-mat/0410408)
- [Observability of a projected new state of matter: a metallic superfluid](https://arxiv.org/pdf/cond-mat/0507605)
- [Observation of a metallic superfluid in a numerical experiment](https://arxiv.org/pdf/cond-mat/0508286)
- [U(1)×U(1) lattice London superconductor](https://arxiv.org/pdf/1006.3311)
- [Violation of the London law](https://arxiv.org/pdf/0706.2411)
