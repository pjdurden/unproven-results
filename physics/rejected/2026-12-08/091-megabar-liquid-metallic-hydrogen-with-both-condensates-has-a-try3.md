# Megabar liquid metallic hydrogen with both condensates has a unique two-condensate equilibrium, and losing either condensate costs a finite energy

- Hypothesis: #91 Metallic hydrogen is a superconducting superfluid ([file](../../hypotheses/091-metallic-hydrogen-is-a-superconducting-superfluid.md), [Lean](../../formal/H091.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [091-megabar-liquid-metallic-hydrogen-with-both-condensates-has-a-try3.lean](091-megabar-liquid-metallic-hydrogen-with-both-condensates-has-a-try3.lean)

## Result
In any world where the hypothesis holds, there is a state with P ≥ 1 Mbar and T > 0, in a liquid metallic phase, with the following properties. Take the total homogeneous Ginzburg–Landau free energy of the two-species liquid,

F(σe, σp) = αe σe + (βe/2) σe² + αp σp + (βp/2) σp²,

over all physical densities σe, σp ≥ 0. Then:

1. F has a unique global minimiser (ρe, ρp), and both entries are strictly positive. The equilibrium therefore has an electron condensate and a proton condensate at the same time. Every other admissible state, including any state where only one species is condensed, has strictly higher free energy.
2. There is an energy gap Δ > 0 between this equilibrium and every partially normal state (σe = 0 or σp = 0). Any state where the electron or the proton condensate is missing has free energy at least F(ρe, ρp) + Δ. So a state with only one condensate can never be the equilibrium, not even approximately: losing either condensate always costs a fixed, finite amount of free energy.

Result also implies the hypothesis back (theorem `reverse`). So, given the pressure, temperature, liquid and metal conditions, "both species condense" is the same as "the free energy has a unique equilibrium with both condensates, separated by a gap from every state with one or no condensate".

## How it follows from the hypothesis
1. **Condensation forces α < 0** (`alpha_neg`). Suppose α ≥ 0. Since β > 0, for every σ ≥ 0 we have f(σ) = ασ + (β/2)σ² ≥ 0 = f(0). Then the uncondensed state minimises f, which contradicts `GLCondensed`.
2. **Write α in terms of a density** (`cond_param`). Since α < 0 and β > 0, set ρ = −α/β > 0. Then α = −βρ.
3. **Complete the square** (`glFree_sq`). With α = −βρ, every σ satisfies f(σ) = f(ρ) + (β/2)(σ − ρ)².
4. **Apply this to both species** (`key`). The hypothesis gives one state (P, T) where both condensates exist, so steps 1 to 3 apply to electrons and to protons there. This gives F(σe, σp) = F(ρe, ρp) + (βe/2)(σe − ρe)² + (βp/2)(σp − ρp)².
5. **Unique minimum.** If (σe, σp) ≠ (ρe, ρp), at least one of the two squared terms is strictly positive and the other is non-negative (`sq_term_pos`, `sq_term_nonneg`). So the inequality is strict.
6. **The gap.** Let Δ = min((βe/2)ρe², (βp/2)ρp²) > 0. If σe = 0, the electron term equals (βe/2)ρe², which is at least Δ, and the proton term is non-negative. The case σp = 0 works the same way.
7. **Converse** (`reverse`). If (ρe, ρp) is the strict minimiser with ρe, ρp > 0, compare it with (0, ρp). This gives fe(ρe) < fe(0), so ρ = 0 does not minimise fe, and the electrons are condensed. The protons follow in the same way using (ρe, 0).

## Why the hypothesis is needed
Result says that at some megabar state with T > 0, hydrogen is a liquid and a metal, and its equilibrium contains two condensates. A world where dense hydrogen is never liquid (such as the one in `notAlways`) cannot satisfy this, even if its GL coefficients would favour condensation. `needs` exhibits such a world. The converse theorem shows that Result holds exactly when the wild claim does, so Result cannot be obtained from the general model without it.

```lean
/-- Total homogeneous GL free-energy density of the electron–proton liquid at state
    `(P, T)` with electron and proton superfluid densities `ρe`, `ρp`. -/
def totalFree (w : World) (P T ρe ρp : ℝ) : ℝ :=
  glFree (w.αe P T) (w.βe P T) ρe + glFree (w.αp P T) (w.βp P T) ρp

/-- At some megabar, positive-temperature liquid metallic state, the two-species free
    energy has a unique global minimiser on the physical quadrant, with both
    condensate densities strictly positive, and every state with at least one species
    normal lies a finite gap `Δ > 0` above it. -/
def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    ∃ ρe ρp : ℝ, 0 < ρe ∧ 0 < ρp ∧
      (∀ σe σp : ℝ, 0 ≤ σe → 0 ≤ σp → ¬ (σe = ρe ∧ σp = ρp) →
          totalFree w P T ρe ρp < totalFree w P T σe σp) ∧
      ∃ Δ : ℝ, 0 < Δ ∧ ∀ σe σp : ℝ, 0 ≤ σe → 0 ≤ σp → (σe = 0 ∨ σp = 0) →
          totalFree w P T ρe ρp + Δ ≤ totalFree w P T σe σp
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: I'd drop this one. It's a correct restatement of the hypothesis, not a result that follows from it.

**On MATCH.** The English accurately describes Result. A strict minimiser over the quadrant is a unique global minimiser, and the gap is stated with the right quantifiers. The extra statements in the English (the `reverse` converse and the `needs` world) are side theorems, not additions to Result. They do not overstate it.

**On FROM_WILD.** This is the decisive point.
- The wild content of the hypothesis is that a megabar liquid metallic phase exists where both species condense. It enters only as the existential (P, T) plus the opaque `isLiquid` and `isMetal` predicates, and Result copies those through unchanged.
- The only real work is textbook algebra. `GLCondensed` ⇒ α < 0, then completing the square, f(σ) = f(ρ) + (β/2)(σ − ρ)², which is the standard single-component Ginzburg–Landau minimum at ρ = −α/β.
- The model assumes the two condensates are decoupled (no density–density cross term). That makes the two-species statement a sum of two copies of the one-species fact, and that sum is what turns both the uniqueness and the gap Δ = min(βᵢρᵢ²/2) into trivial bounds.
- By the authors' own `reverse` theorem, Result is equivalent to the Hypothesis. The "Why the hypothesis is needed" section only shows that you can't prove an existential about undefined predicates without assuming it. That is decorative, not physics.
- None of the physics Babaev–Sudbø–Ashcroft are known for appears here: no gauge field, no vortices, no magnetic-field-driven superconductor→superfluid transition, no use of the masses mₑ and mₚ.

**On NOVELTY.** The Ginzburg–Landau homogeneous minimum and condensation energy are standard textbook material. The two-component GL model of liquid metallic hydrogen, with separate proton and electron condensates coupled only through the gauge field, is the model of the source papers themselves. Nothing new is added.

Searches: "Babaev Sudbo Ashcroft two-component Ginzburg-Landau metallic hydrogen superconducting superfluid". The results confirm the model is the published one, and as of the 2004–2005 papers found, the predictions are theoretical, with no experimental confirmation.

Sources:
- [arXiv cond-mat/0410408](https://arxiv.org/abs/cond-mat/0410408)
- [APS March Meeting 2005 abstract B32.10](https://archive.aps.org/mar/2005/b32/10)
- [arXiv cond-mat/0411761](https://arxiv.org/pdf/cond-mat/0411761)
- [arXiv cond-mat/0508286](https://arxiv.org/pdf/cond-mat/0508286)
- [arXiv 0903.3339](https://web3.arxiv.org/pdf/0903.3339)
