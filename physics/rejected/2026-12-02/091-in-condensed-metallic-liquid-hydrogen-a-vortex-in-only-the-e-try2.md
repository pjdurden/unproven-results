# In condensed metallic liquid hydrogen, a vortex in only the electron condensate or only the proton condensate carries a fraction of a flux quantum strictly between 0 and 1

- Hypothesis: #91 Metallic hydrogen is a superconducting superfluid ([file](../../hypotheses/091-metallic-hydrogen-is-a-superconducting-superfluid.md), [Lean](../../formal/H091.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [091-in-condensed-metallic-liquid-hydrogen-a-vortex-in-only-the-e-try2.lean](091-in-condensed-metallic-liquid-hydrogen-a-vortex-in-only-the-e-try2.lean)

## Result
Take one condensate at its Ginzburg–Landau equilibrium density ρ\* = max(0, −α/β). Its London phase stiffness is k = ρ\*/m. The electron stiffness is k_e and the proton stiffness is k_p.

The two condensates have opposite charges and share one vector potential. For a vortex with phase windings (n_e, n_p), let a be the enclosed flux in units of the flux quantum Φ₀. Integrated over the vortex, the London energy is

E(a) = k_e (n_e + a)² + k_p (n_p − a)².

Result: there is a pressure P ≥ 1 Mbar and a temperature T > 0 where hydrogen is a metallic liquid and both of the following hold:
1. The elementary electron vortex (1,0) has a unique energy-minimising flux a, and −1 < a < 0.
2. The elementary proton vortex (0,1) has a unique energy-minimising flux b, and 0 < b < 1.

So neither elementary vortex carries a whole flux quantum. Ordinary superconductors always quantise flux in integer units, and that rule fails here.

## How it follows from the hypothesis
1. (`alpha_neg`) If β > 0 and the species is GL-condensed, then α < 0. If α ≥ 0, then f(σ) = ασ + (β/2)σ² ≥ 0 = f(0) for every σ ≥ 0, so ρ = 0 would be the minimiser.
2. (`eqDensity_pos`) If α < 0 and β > 0, the equilibrium density max(0, −α/β) is strictly positive. Since m_e > 0 and m_p > m_e > 0, both stiffnesses satisfy k_e > 0 and k_p > 0 at the state the hypothesis supplies.
3. (`elec_vortex`) Let s = k_e + k_p > 0 and a = −k_e/s. The identity E(y) − E(a) = s (y − a)² holds because s·a = −k_e. So a is the unique strict minimiser. Since 0 < k_e < s, we get −1 < a < 0.
4. (`prot_vortex`) In the same way, b = k_p/s satisfies E(y) − E(b) = s (y − b)², and 0 < b < 1.
5. (`main`) Steps 1 and 2 applied to both species at the hypothesised (P, T) give k_e > 0 and k_p > 0. Steps 3 and 4 then give the fractional fluxes at that megabar metallic liquid state.

## Why the hypothesis is needed
Fractional flux needs both condensates at once. If the protons are not condensed (α_p ≥ 0), then k_p = 0. The proton "vortex" energy becomes k_e·b², whose only minimiser is b = 0, so no fractional minimiser exists. In the same way, if only the electrons were absent, the electron vortex would have its unique minimiser at a = 0. With a single condensate you get ordinary integer flux quantisation. The theorem `needs` builds a world where only the electrons condense (α_e = −1, α_p = +1) and shows that Result fails there.

The result is limited to the homogeneous GL densities plus the London (phase-gradient) energy of one vortex. It says nothing about core structure or about the magnetic-field-driven transition.

```lean
/-- Equilibrium GL density of one condensate: the minimiser of `glFree` on `ρ ≥ 0`. -/
def eqDensity (α β : ℝ) : ℝ := max 0 (-α / β)

/-- London phase stiffness `ρ/m` of the electron condensate at `(P, T)`. -/
def stiffE (w : World) (P T : ℝ) : ℝ := eqDensity (w.αe P T) (w.βe P T) / w.me

/-- London phase stiffness `ρ/m` of the proton condensate at `(P, T)`. -/
def stiffP (w : World) (P T : ℝ) : ℝ := eqDensity (w.αp P T) (w.βp P T) / w.mp

/-- London energy of a vortex with electron winding `ne`, proton winding `np` and
    enclosed flux `a` (in flux quanta). Electrons have charge −e and protons +e,
    so they couple to the shared vector potential with opposite signs. -/
def vortexE (ke kp ne np a : ℝ) : ℝ := ke * (ne + a) ^ 2 + kp * (np - a) ^ 2

/-- At some megabar, positive-temperature, metallic liquid state, the elementary
    electron vortex and the elementary proton vortex each have a unique
    energy-minimising flux, and that flux is a strict fraction of one flux quantum. -/
def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    (∃ a : ℝ, -1 < a ∧ a < 0 ∧ ∀ y : ℝ, y ≠ a →
      vortexE (stiffE w P T) (stiffP w P T) 1 0 a < vortexE (stiffE w P T) (stiffP w P T) 1 0 y) ∧
    (∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∀ y : ℝ, y ≠ b →
      vortexE (stiffE w P T) (stiffP w P T) 0 1 b < vortexE (stiffE w P T) (stiffP w P T) 0 1 y)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match:** The English text says what `Result` says and no more. It claims that at some P ≥ 1e11 Pa and T > 0, in a liquid metallic state, the (1,0) vortex has a unique minimising flux a with −1 < a < 0, and the (0,1) vortex has a unique minimising flux b with 0 < b < 1. It is also open about the limits: London energy only, no core structure, no field-driven transition.
- **From the wild part:** The proof only takes two facts from the hypothesis: k_e > 0 and k_p > 0. Once you have those, minimising a sum of two weighted squares gives a = −k_e/(k_e+k_p), which is just algebra. The flux is fractional for any two condensates with opposite charges and positive stiffness. Nothing depends on hydrogen, megabar pressure, the protons being a liquid, or the system being a metal.
  - `isLiquid`, `isMetal`, the pressure bound and T > 0 are copied straight from the hypothesis's witness into the result. The proof never uses them.
  - The new ingredient in the wild claim is proton condensation. The proof uses it only to get a positive coefficient, which is a trivial use of it.
  - The `needs` argument only shows that a model with one condensate has no fractional flux. That is a fact about the model, not about metallic hydrogen.
  - So `Result` is a known consequence of the two-component London model applied to the hypothesis's witness. It is not a new consequence of metallic hydrogen being a superconducting superfluid.
- **Novelty:** This is standard and well known.
  - Babaev's 2002 PRL (cond-mat/0111192) derived fractional flux Φ₀·k_i/(k_1+k_2) in two-gap superconductors and explicitly applied it to liquid metallic hydrogen.
  - The source paper itself (Babaev–Sudbø–Ashcroft, cond-mat/0410408) relies on these fractional-flux vortices.
  - Babaev et al. 2009 (0903.3339) studied fractional vortices in metallic hydrogen, including field delocalisation and flux inversion.
  - Silaev 2011 (1008.1194) proposed partial vortex penetration as a test for proton superconductivity in liquid metallic hydrogen.
- **Searches:** "Babaev fractional flux vortices two-component superconductor metallic hydrogen electron proton".
- **Verdict:** Not worth keeping. It is a known textbook consequence, and the hypothesis is only used to supply positive coefficients.

Sources:
- [Vortices with fractional flux in two-gap superconductors and in extended Faddeev model](https://arxiv.org/pdf/cond-mat/0111192)
- [Magnetic field delocalization and flux inversion in fractional vortices in two-component superconductors](https://arxiv.org/pdf/0903.3339)
- [Stable fractional flux vortices and unconventional magnetic state in two-component superconductors](https://arxiv.org/pdf/1008.1194)
- [arXiv cond-mat/0201488](https://arxiv.org/pdf/cond-mat/0201488)
