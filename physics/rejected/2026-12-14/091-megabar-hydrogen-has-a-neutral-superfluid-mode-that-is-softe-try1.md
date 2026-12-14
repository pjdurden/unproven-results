# Megabar hydrogen has a neutral superfluid mode that is softer than either condensate

- Hypothesis: #91 Metallic hydrogen is a superconducting superfluid ([file](../../hypotheses/091-metallic-hydrogen-is-a-superconducting-superfluid.md), [Lean](../../formal/H091.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [091-megabar-hydrogen-has-a-neutral-superfluid-mode-that-is-softe-try1.lean](091-megabar-hydrogen-has-a-neutral-superfluid-mode-that-is-softe-try1.lean)

## Result
At some pressure of at least 1 Mbar and some positive temperature, hydrogen is a metallic liquid in which both of the following hold:

- **Each condensate has an equilibrium density.** The electron and proton Ginzburg–Landau free energies each have a global minimiser on ρ ≥ 0, and these densities ρe and ρp are strictly positive.
- **There is a neutral superfluid mode, and it is softer than either condensate.** Take the London stiffnesses a = ρe/me and b = ρp/mp. The neutral (charge-free, superfluid) mode has stiffness K = ab/(a+b). K is strictly positive and strictly smaller than both the electronic stiffness ρe/me and the protonic stiffness ρp/mp.

So the two-component liquid always carries a gapless neutral mode that is phase-stiff. That mode is strictly weaker than either species would be on its own.

## How it follows from the hypothesis
1. **A condensed species has a negative quadratic coefficient (`alpha_neg`).** If α ≥ 0 and β > 0, then for every σ ≥ 0 we have f(σ) = ασ + (β/2)σ² ≥ 0 = f(0). So ρ = 0 would be the minimiser, which contradicts `GLCondensed`. Hence α < 0.
2. **Completing the square (`min_of`).** If α = −βρ, then f(σ) − f(ρ) = (β/2)(σ − ρ)² ≥ 0. So ρ is a global minimiser.
3. **The minimiser is positive (`minimizer`).** With α < 0 and β > 0, ρ* = −α/β > 0 satisfies α = −βρ*. By step 2 it is the equilibrium density. This applies to electrons and to protons separately.
4. **Bounds on the neutral stiffness (`stiff`).** For a, b > 0, K = ab/(a+b) is positive, and K < a because ab < a(a+b) ⇔ 0 < a². The same argument gives K < b.
5. **Putting it together (`main`).** The hypothesis gives the state (P, T) with P ≥ 1e11, T > 0, liquid and metallic, with both species condensed. Steps 1 to 3 give the two densities. Step 4, with a = ρe/me and b = ρp/mp (both positive because me > 0 and mp > me > 0), gives the stiffness bounds.
6. **Converse (`reverse`).** Suppose ρ > 0 minimises f. Comparing with σ = 0 gives αρ ≤ −(β/2)ρ². If ρ = 0 were also a minimiser, then f(ρ/2) ≤ −(β/8)ρ² < 0 = f(0), which is a contradiction. So each species is condensed, and Result implies Hypothesis.

## Why the hypothesis is needed
Take a world where hydrogen is never liquid (`isLiquid` is always false). Then no state satisfies Result, so it fails. Result requires a metallic liquid at megabar pressure in which both species have positive equilibrium densities. By the converse, that is exactly the two-condensate claim.

```lean
/-- London stiffness of the neutral (superfluid) mode of a two-component condensate
    with densities `ρe`, `ρp` and masses `me`, `mp`. -/
def neutralStiffness (me mp ρe ρp : ℝ) : ℝ :=
  (ρe / me) * (ρp / mp) / (ρe / me + ρp / mp)

def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    ∃ ρe ρp : ℝ, 0 < ρe ∧ 0 < ρp ∧
      (∀ σ : ℝ, 0 ≤ σ → glFree (w.αe P T) (w.βe P T) ρe ≤ glFree (w.αe P T) (w.βe P T) σ) ∧
      (∀ σ : ℝ, 0 ≤ σ → glFree (w.αp P T) (w.βp P T) ρp ≤ glFree (w.αp P T) (w.βp P T) σ) ∧
      0 < neutralStiffness w.me w.mp ρe ρp ∧
      neutralStiffness w.me w.mp ρe ρp < ρe / w.me ∧
      neutralStiffness w.me w.mp ρe ρp < ρp / w.mp
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- MATCH: Most of the English summary matches Result: there are positive GL minimisers ρe and ρp, and K = ab/(a+b) is positive and below both a and b. The English overclaims in three places, though. (i) It says the liquid "always carries a gapless neutral mode that is phase-stiff". Result never states or proves anything about a gap, a mode spectrum, or "always". It is a single existential over (P, T). (ii) It calls K "the neutral (charge-free, superfluid) mode", but in Result `neutralStiffness` is just a defined algebraic expression. Nothing ties it to the charge-neutral phase combination θe − θp or to any dynamics, so the physical reading is put in by the definition and not derived. (iii) Neither Result nor `World` has a gauge field, currents or charges, so "charge-free" has no formal content. Because of these, the answer is NO.
- FROM_WILD: The wild part of the hypothesis is that there is a megabar liquid metallic state with both condensates present. Result does not depend on it in any meaningful way. The author's own `reverse` step shows that Result's first half is equivalent to the Hypothesis: it just rewrites "ρ = 0 is not a minimiser" as "there is a ρ* = −α/β > 0 that is a minimiser". The only extra content is the stiffness bounds, and those are pure algebra that holds for any a, b > 0: ab/(a+b) < min(a, b) is the half-harmonic-mean inequality (springs in series). They need no physics and nothing from the hypothesis beyond ρ > 0 and m > 0. The hypothesis is used only to get positive numbers to plug in. The `me < mp` assumption is never needed, since positivity of mp is enough. So this is a restatement plus a textbook inequality. NO.
- NOVELTY: This is well known. The two-component GL model separating charged and neutral modes, with the neutral phase stiffness built from the densities over masses in exactly this reduced, harmonic-type combination and a massless (gapless) neutral O(2) mode, is in Babaev, cond-mat/0201488 (2002). The metallic-hydrogen application is Babaev–Sudbø–Ashcroft, Nature 431 (2004), cond-mat/0410408. Neutral-mode behaviour in a magnetic field is in Babaev et al., cond-mat/0507605. The fact that the neutral mode is softer than either bare stiffness follows immediately from the formula, and that literature already contains it implicitly. Search used: "Babaev two-component superconductor neutral mode stiffness metallic hydrogen charged neutral modes separation".
- Verdict: not worth keeping. It renames the hypothesis and adds a trivial inequality, and the "physics" is carried entirely by the definitions.

Sources:
- [arXiv cond-mat/0201488](https://arxiv.org/pdf/cond-mat/0201488)
- [arXiv cond-mat/0410408](https://arxiv.org/abs/cond-mat/0410408)
- [arXiv cond-mat/0507605](https://web3.arxiv.org/pdf/cond-mat/0507605)
- [arXiv cond-mat/0411031](https://arxiv.org/abs/cond-mat/0411031)
- [arXiv 0706.2411](https://br.arxiv.org/pdf/0706.2411)
- [APS March 2008 L40.6](https://meetings-archive.aps.org/mar/2008/l40/6)
