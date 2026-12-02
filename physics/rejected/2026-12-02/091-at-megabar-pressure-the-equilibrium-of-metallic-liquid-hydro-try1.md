# At megabar pressure, the equilibrium of metallic liquid hydrogen has both species condensed and beats every single-condensate state

- Hypothesis: #91 Metallic hydrogen is a superconducting superfluid ([file](../../hypotheses/091-metallic-hydrogen-is-a-superconducting-superfluid.md), [Lean](../../formal/H091.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [091-at-megabar-pressure-the-equilibrium-of-metallic-liquid-hydro-try1.lean](091-at-megabar-pressure-the-equilibrium-of-metallic-liquid-hydro-try1.lean)

## Result
Suppose the hypothesis holds. Then there is a pressure P ≥ 1 Mbar and a temperature T > 0 at which hydrogen is a metallic liquid with the following property. Write the total homogeneous Ginzburg–Landau free energy of electrons and protons as F(ρe, ρp) = f_e(ρe) + f_p(ρp). There are densities ρe > 0 and ρp > 0 such that:

1. (ρe, ρp) is a global minimiser of F on the quadrant ρe, ρp ≥ 0.
2. F(ρe, ρp) is strictly lower than the free energy of every state with only one condensate. This covers both the electron-only states (σ, 0) and the proton-only states (0, σ), for any σ ≥ 0.

So the hypothesis implies more than "both species can condense". The true thermodynamic ground state is the two-component condensate. Any state with only a superconductor, or only a superfluid, has strictly higher free energy.

## How it follows from the hypothesis
1. **Condensation forces α < 0.** Take one species with β > 0. If α ≥ 0, then f(σ) = ασ + (β/2)σ² ≥ 0 = f(0) for every σ ≥ 0, so the empty state minimises f and the species is not condensed. So GLCondensed together with β > 0 gives α < 0 (`alpha_neg_of_condensed`).
2. **There is an explicit minimiser with negative energy.** Let ρ = −α/β. Since α < 0 and β > 0, ρ > 0, and βρ = −α.
   - From βρ = −α we get f(σ) − f(ρ) = (β/2)(σ − ρ)² ≥ 0, so ρ minimises f over all real σ.
   - We also get f(ρ) = −(β/2)ρ² < 0 (`gl_min_exists`).
3. **Apply this to each species.** The hypothesis gives a megabar metallic liquid state (P, T) where electrons and protons are both condensed. Steps 1 and 2 then give ρe > 0 and ρp > 0, each minimising its own free energy with a negative value.
4. **Global minimum.** The two homogeneous free energies are separate, so F(ρe, ρp) = f_e(ρe) + f_p(ρp) ≤ f_e(σe) + f_p(σp) for every σe, σp.
5. **It strictly beats single-condensate states.** For example, F(ρe, ρp) ≤ f_e(σ) + f_p(ρp) < f_e(σ) + 0 = F(σ, 0), because f_p(ρp) < 0 = f_p(0). The proton-only case works the same way.
6. **The converse also holds (`reverse`).** Take the strict inequality against the state (0, ρp). It gives f_e(ρe) < 0 = f_e(0), so the electrons are condensed. The protons are handled the same way. So the Result is equivalent to the hypothesis.

## Why the hypothesis is needed
Without the hypothesis, nothing forces any megabar state to be a metallic liquid, and nothing forces either α to be negative.

The `needs` theorem uses a world in which hydrogen is never liquid. There, no state can satisfy the Result, even though the GL coefficients would allow condensation. In worlds where one α is non-negative, the single-condensate or empty state would win instead.

The `reverse` theorem shows the Result is exactly as strong as the hypothesis. The Result is stated in terms of minimising the energy, not in terms of the sign of α.

```lean
/-- Total homogeneous GL free energy of the electron and proton condensates at (P, T). -/
def totalFree (w : World) (P T ρe ρp : ℝ) : ℝ :=
  glFree (w.αe P T) (w.βe P T) ρe + glFree (w.αp P T) (w.βp P T) ρp

/-- At some megabar, positive-temperature, metallic liquid state, the global minimiser of
    the total free energy has both densities strictly positive and strictly beats every
    single-condensate (electron-only or proton-only) state. -/
def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    ∃ ρe ρp : ℝ, 0 < ρe ∧ 0 < ρp ∧
      (∀ σe σp : ℝ, 0 ≤ σe → 0 ≤ σp → totalFree w P T ρe ρp ≤ totalFree w P T σe σp) ∧
      (∀ σ : ℝ, 0 ≤ σ →
        totalFree w P T ρe ρp < totalFree w P T σ 0 ∧
        totalFree w P T ρe ρp < totalFree w P T 0 σ)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH: NO.** The English contradicts itself and overclaims. It says "the hypothesis implies more than 'both species can condense'", but it also says (and the `reverse` theorem shows) that the Result is equivalent to the Hypothesis. So it implies nothing more. The English also calls the result "the true thermodynamic ground state" and talks about "only a superconductor, or only a superfluid". But Result only covers the homogeneous, decoupled quartic GL energy with no gradients, no gauge field and no vortex or magnetic-field physics. Calling the electron-only and proton-only states "superconductor only / superfluid only" misreads BSA. In their paper, superfluidity versus superconductivity is about how the two coupled phases behave under a magnetic field, not which species condenses. The "If true" consequence (a field turns the superconductor into a superfluid) is not touched at all.
- **FROM_WILD: NO.** Result is a restatement. `reverse` proves Result ⇔ Hypothesis. The reasoning is textbook single-variable algebra: GLCondensed with β > 0 forces α < 0, the minimiser is ρ = −α/β with f(ρ) < 0, and the separable sum gives the rest. The physics claims (liquid, metal, ≥ 1 Mbar) are opaque Props that are just carried through. The `sat` theorem satisfies them with `True`. None of the content is about hydrogen. The same theorem holds for any two decoupled GL condensates.
- **NOVELTY: KNOWN.** Minimising a decoupled two-component GL energy by completing the square (|ψ|² = −α/β, condensation energy −α²/2β per component) is standard textbook material. It is also the starting point of the BSA two-component GL model, which has no intrinsic Josephson coupling between the condensates. Search: "Babaev Sudbo Ashcroft two-component superconductor metallic hydrogen Ginzburg-Landau electronic and protonic condensates".
- **Verdict:** Not worth keeping. It is a trivial restatement of the hypothesis dressed in physics labels.

Sources:
- [arXiv cond-mat/0410408 (Babaev, Sudbø, Ashcroft)](https://arxiv.org/abs/cond-mat/0410408)
- [arXiv cond-mat/0411031](https://arxiv.org/abs/cond-mat/0411031)
- [APS Physics Focus: Two Quantum States for the Price of One](https://physics.aps.org/story/v16/st11)
- [APS MAR 2005 abstract: superconductor to superfluid transition in liquid metallic hydrogen](https://archive.aps.org/mar/2005/b32/10)
- [arXiv cond-mat/0507605](https://web3.arxiv.org/pdf/cond-mat/0507605)
