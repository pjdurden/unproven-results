# Megabar liquid metallic hydrogen has a neutral superflow that the magnetic field cannot screen

- Hypothesis: #91 Metallic hydrogen is a superconducting superfluid ([file](../../hypotheses/091-metallic-hydrogen-is-a-superconducting-superfluid.md), [Lean](../../formal/H091.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [091-megabar-liquid-metallic-hydrogen-has-a-neutral-superflow-tha-try3.lean](091-megabar-liquid-metallic-hydrogen-has-a-neutral-superflow-tha-try3.lean)

## Result
At some state point with pressure P ≥ 1 Mbar and temperature T > 0, where hydrogen is a metallic liquid, the following hold:

- Equilibrium Ginzburg–Landau condensate densities exist for both the electron species and the proton species.
- Take any pair of such equilibria. Look at the London kinetic energy of a uniform phase gradient (ge for electrons, gp for protons) in a uniform vector potential A. The two charges are opposite, so the energy is

  E = (ρe/me)/2 · (ge + A)² + (ρp/mp)/2 · (gp − A)²  (units ħ = e = 1).

  There is a stiffness κ > 0 with E ≥ κ (ge + gp)² for every ge, gp and A. The bound is sharp: for every ge and gp, some A gives exactly E = κ (ge + gp)².

The vector potential can absorb any charged, anti-correlated phase twist. It can never absorb the co-winding combination θe + θp. That combination is a true neutral superfluid mode with a strictly positive rigidity. Optimising over A identifies the rigidity as κ = ½ (ρe/me)(ρp/mp)/(ρe/me + ρp/mp). The proof also shows the converse: this unscreenable rigidity at such a state point implies the hypothesis.

## How it follows from the hypothesis
1. **Condensed means α < 0.** If α ≥ 0 and β > 0, then f(σ) = ασ + (β/2)σ² ≥ 0 = f(0) for all σ ≥ 0. That contradicts `GLCondensed`.
2. **Equilibria exist.** With α < 0, the point ρ* = −α/β ≥ 0 satisfies f(σ) − f(ρ*) = (β/2)(σ + α/β)² ≥ 0. So ρ* is a global minimiser on ρ ≥ 0. This gives an equilibrium for each species.
3. **Every equilibrium density is strictly positive.** If an equilibrium had ρ = 0, then ρ = 0 would minimise f on ρ ≥ 0. That is exactly the negation of `GLCondensed`.
4. **Completing the square in the gauge field.** Write a = ρe/me > 0 and b = ρp/mp > 0. Then
   a/2 (ge+A)² + b/2 (gp−A)² = ab/(2(a+b)) · (ge+gp)² + (a+b)/2 · (A − (b·gp − a·ge)/(a+b))².
5. **Conclusion.** The second term in step 4 is nonnegative. This gives the lower bound with κ = ab/(2(a+b)) > 0. Choosing A at the vertex of the square attains the bound.
6. **Converse.** Suppose one species were not condensed. Then ρ = 0 is an equilibrium for it. Put the whole gradient in that species, with A = 0. The energy is then 0 while κ (ge+gp)² = κ > 0, which is a contradiction.

## Why the hypothesis is needed
Take a world where the electrons are not condensed (αe = 1) and the protons are (αp = −1, with β = 1 for both). This world is liquid and metallic everywhere. At every state point the equilibria are ρe = 0 and ρp = 1. Then an electron-only twist (ge = 1, gp = 0, A = 0) costs zero energy, so no κ > 0 exists. In physical terms, with only one charged condensate the gauge field screens every phase gradient. There is no neutral superfluid mode, only an ordinary superconductor. The rigidity needs the wild claim that both electrons and protons condense at once.

```lean
/-- `ρ` is an equilibrium condensate density: a global minimiser of the GL energy on `ρ ≥ 0`. -/
def IsGLEquilibrium (α β ρ : ℝ) : Prop :=
  0 ≤ ρ ∧ ∀ σ : ℝ, 0 ≤ σ → glFree α β ρ ≤ glFree α β σ

/-- London kinetic energy density (units ħ = e = 1) of uniform phase gradients `ge`
    (electrons, charge −e) and `gp` (protons, charge +e) in a uniform vector potential `A`. -/
def londonEnergy (ρe me ρp mp ge gp A : ℝ) : ℝ :=
  ρe / me / 2 * (ge + A) ^ 2 + ρp / mp / 2 * (gp - A) ^ 2

def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    (∃ ρe ρp : ℝ, IsGLEquilibrium (w.αe P T) (w.βe P T) ρe ∧
                  IsGLEquilibrium (w.αp P T) (w.βp P T) ρp) ∧
    ∀ ρe ρp : ℝ, IsGLEquilibrium (w.αe P T) (w.βe P T) ρe →
                 IsGLEquilibrium (w.αp P T) (w.βp P T) ρp →
      ∃ κ : ℝ, 0 < κ ∧
        (∀ ge gp A : ℝ, κ * (ge + gp) ^ 2 ≤ londonEnergy ρe w.me ρp w.mp ge gp A) ∧
        (∀ ge gp : ℝ, ∃ A : ℝ, londonEnergy ρe w.me ρp w.mp ge gp A = κ * (ge + gp) ^ 2)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English says more than the Result does.
  - **"Magnetic field cannot screen" is not tested.** The Result uses only a *uniform* vector potential A, which means the magnetic field is zero. Nothing about screening a real field, Meissner response or vortices appears.
  - **"True neutral superfluid mode" is interpretation.** Nothing in the Result defines a superfluid. Its actual content is that the form a(ge+A)²/2 + b(gp−A)²/2 has a minimum over A of κ(ge+gp)², with κ>0.
  - **The converse is not in the Result.** The English says "the proof also shows the converse", but that statement is outside the Result.
  - **The κ formula is fine.** The sharp bound pins κ down, so the stated value is implied.
  - **"Liquid" and "metallic" are empty.** `isLiquid` and `isMetal` are free predicates that are just copied from the Hypothesis.
- **FROM_WILD:**
  - **All the Hypothesis supplies is "both α<0".** Two lines of quadratic algebra turn that into "both densities ρ>0". The rest is completing the square in A for two opposite charges coupled to one gauge field.
  - **The result is about two-component models, not hydrogen.** It holds for any model with two condensates of opposite charge, so it says nothing specific about hydrogen.
  - **The physical inputs are modelling choices.** The opposite charges and the coupling only through the gauge field are written into `World` and `londonEnergy`. They do not come from the wild claim.
  - **The wild parts do no work.** Megabar pressure, the liquid state and proton pairing are decorative.
  - **The Result restates the Hypothesis.** The neutral co-moving mode with stiffness ab/(2(a+b)) is the defining feature of the BSA two-component model. It just restates "both condensed".
  - **The real prediction is missing.** The striking claim is the field-driven switch from superconductor to superfluid, and the Result does not touch it.
- **NOVELTY:** Standard and known. The neutral, field-decoupled co-directed mode is in:
  - Babaev 2002, cond-mat/0201488
  - Babaev, Sudbø & Ashcroft, Nature 431, 666 (2004), cond-mat/0410408
  - Follow-ups cond-mat/0507605 and cond-mat/0508286, which note that the neutral superfluid mode does not couple to the magnetic field

  I ran one web search: "Babaev two-component superconductor opposite charges neutral mode not screened metallic hydrogen phase stiffness".

Sources:
- [arXiv cond-mat/0410408](https://arxiv.org/abs/cond-mat/0410408)
- [arXiv cond-mat/0201488](https://arxiv.org/pdf/cond-mat/0201488)
- [arXiv cond-mat/0507605](https://arxiv.org/pdf/cond-mat/0507605)
- [arXiv cond-mat/0508286](https://arxiv.org/pdf/cond-mat/0508286)
- [arXiv 0706.2411](https://br.arxiv.org/pdf/0706.2411)
- [APS MAR08 L40.6](https://meetings-archive.aps.org/mar/2008/l40/6)
