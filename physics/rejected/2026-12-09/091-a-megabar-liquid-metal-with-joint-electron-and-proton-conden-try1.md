# A megabar liquid metal with joint electron and proton condensates has a positive neutral superfluid stiffness, smaller than either single-species stiffness

- Hypothesis: #91 Metallic hydrogen is a superconducting superfluid ([file](../../hypotheses/091-metallic-hydrogen-is-a-superconducting-superfluid.md), [Lean](../../formal/H091.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [091-a-megabar-liquid-metal-with-joint-electron-and-proton-conden-try1.lean](091-a-megabar-liquid-metal-with-joint-electron-and-proton-conden-try1.lean)

## Result
For any World, the Hypothesis implies that there is a pressure P ≥ 1 Mbar and a temperature T > 0 at which hydrogen is a metallic liquid and the following hold:

1. The combined two-condensate free energy F(ρe, ρp) = f_e(ρe) + f_p(ρp) has a global minimum on the quadrant ρe, ρp ≥ 0 at a point where both densities are strictly positive.
2. The minimum value is strictly negative, so the two-condensate state has a nonzero condensation energy.
3. At that point, the neutral superfluid stiffness J_n = (ρe/me)(ρp/mp)/(ρe/me + ρp/mp) satisfies 0 < J_n < ρp/mp.

J_n is the series combination of the two species' stiffnesses ρ/m. In a two-component system with opposite charges, it is the stiffness of the mode that the gauge field does not screen, the neutral (superfluid) mode. So the hypothesis implies an equilibrium state with a genuine neutral superfluid mode that has nonzero rigidity. That rigidity is strictly smaller than the proton stiffness by itself, and by symmetry smaller than the electron stiffness too.

## How it follows from the hypothesis
1. (`cond_neg`) For β > 0, GLCondensed α β forces α < 0. If α ≥ 0, then for every σ ≥ 0 we have f(σ) = ασ + (β/2)σ² ≥ 0 = f(0). So ρ = 0 would be a minimiser, which contradicts condensation.
2. (`opt`) For β > 0 and α < 0, set ρ* = −α/β > 0, so α = −βρ*. Then f(σ) − f(ρ*) = (β/2)(σ − ρ*)² ≥ 0, so ρ* is a global minimiser. Also f(ρ*) = −(β/2)ρ*² < 0.
3. (`main`) Apply steps 1 and 2 to the electrons and the protons at the (P, T) supplied by the Hypothesis. This gives ρe, ρp > 0, and each one minimises its own free energy.
4. The free energy F is a sum of the two separate free energies, so the pair (ρe, ρp) minimises F, and F(ρe, ρp) < 0.
5. The relation me < mp gives mp > 0. So a = ρe/me > 0 and b = ρp/mp > 0. Then J_n = ab/(a + b) > 0, and ab < b(a + b) gives J_n < b.

## Why the hypothesis is needed
The Result asserts a megabar, positive-temperature, liquid, metallic state carrying two nonzero condensates. A World whose hydrogen is never liquid (`needs`) satisfies everything in the structure but has no such state, so the Result fails there.

The converse also holds (`reverse`):
- Suppose a joint minimiser has ρe > 0. Comparing F at (ρe, ρp) with F at (0, ρp) gives αe < 0.
- By step 2, αe < 0 means the electrons are condensed.
- The same argument with (ρe, 0) shows the protons are condensed.

So the Result is equivalent to the Hypothesis.

```lean
/-- Total homogeneous free energy of the two condensates at state (P, T). -/
def twoFree (w : World) (P T ρe ρp : ℝ) : ℝ :=
  glFree (w.αe P T) (w.βe P T) ρe + glFree (w.αp P T) (w.βp P T) ρp

/-- Stiffness of the neutral (superfluid) mode of a two-component condensate:
    the series combination of the species stiffnesses ρ/m. -/
def neutralStiffness (me mp ρe ρp : ℝ) : ℝ :=
  (ρe / me) * (ρp / mp) / (ρe / me + ρp / mp)

def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    ∃ ρe ρp : ℝ, 0 < ρe ∧ 0 < ρp ∧
      (∀ σe σp : ℝ, 0 ≤ σe → 0 ≤ σp → twoFree w P T ρe ρp ≤ twoFree w P T σe σp) ∧
      twoFree w P T ρe ρp < 0 ∧
      0 < neutralStiffness w.me w.mp ρe ρp ∧
      neutralStiffness w.me w.mp ρe ρp < ρp / w.mp
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH fails.** The headline says the neutral stiffness is "smaller than either single-species stiffness." `Result` only proves `J_n < ρp/mp`. It never states `J_n < ρe/me`. The phrase "by symmetry smaller than the electron stiffness too" is true of the formula, but it isn't in `Result`, so the English claims more than Lean proves. Several other phrases are interpretation that `Result` doesn't contain: "the mode the gauge field does not screen," "genuine neutral superfluid mode," and "superconductor and superfluid." `neutralStiffness` is just a defined algebraic expression. Nothing in `Result` involves a gauge field, a charge, or a mode.
- **FROM_WILD fails.** The wild content is liquid metallic hydrogen at megabar pressure with protons Cooper-paired. In the Lean that content is only the uninterpreted predicates `isLiquid`/`isMetal` plus "α < 0" for each species, and `Result` passes all of it through unchanged. Everything else is textbook math:
  - minimizing a quadratic, ρ* = −α/β, with energy −(β/2)ρ*² < 0;
  - separable minimization of a sum, because the two condensates are uncoupled by construction;
  - the inequality ab/(a+b) < b for positive a and b.
  
  The writeup itself shows `Result` ⇔ `Hypothesis` (`reverse`), so `Result` is a restatement of the hypothesis with standard GL algebra added. Nothing in it depends on the physics being true.
- **NOVELTY: known.** Babaev–Sudbø–Ashcroft (Nature 2004, cond-mat/0410408) and Babaev's earlier two-component papers already describe two separately conserved condensates in metallic hydrogen, coupled only through the gauge field. They split the phase stiffness into a charged mode and a neutral (superfluid) mode, and the neutral mode's stiffness is this series combination of ρe/me and ρp/mp. The follow-up PRL on observability (cond-mat/0507605) and Smørgrav et al. on vortex matter (cond-mat/0411031) use the same decomposition. My search found no new result here.
- **Verdict: not worth keeping.** It's a tautological repackaging plus elementary inequalities, and the English oversells it.

Search: "Babaev Sudbo Ashcroft two-component superconductor neutral mode stiffness metallic hydrogen superfluid"

Sources:
- [Babaev, Sudbø, Ashcroft, cond-mat/0410408](https://arxiv.org/abs/cond-mat/0410408)
- [Observability of a projected new state of matter: a metallic superfluid, cond-mat/0507605](https://arxiv.org/abs/cond-mat/0507605)
- [Smørgrav et al., cond-mat/0411031](https://web3.arxiv.org/pdf/cond-mat/0411031)
- [APS Focus: Two Quantum States for the Price of One](https://physics.aps.org/story/v16/st11)
- [APS March Meeting 2008 abstract, multicomponent superconductors](https://meetings-archive.aps.org/mar/2008/l40/6)
