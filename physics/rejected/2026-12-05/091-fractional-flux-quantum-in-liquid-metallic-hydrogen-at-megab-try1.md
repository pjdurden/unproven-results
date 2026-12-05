# Fractional flux quantum in liquid metallic hydrogen at megabar pressure

- Hypothesis: #91 Metallic hydrogen is a superconducting superfluid ([file](../../hypotheses/091-metallic-hydrogen-is-a-superconducting-superfluid.md), [Lean](../../formal/H091.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [091-fractional-flux-quantum-in-liquid-metallic-hydrogen-at-megab-try1.lean](091-fractional-flux-quantum-in-liquid-metallic-hydrogen-at-megab-try1.lean)

## Result
Take any model of dense hydrogen that satisfies the hypothesis. It has a pressure P ≥ 1 Mbar and a temperature T > 0 where hydrogen is a metallic liquid. At that point, a vortex in the electron condensate alone carries only part of a flux quantum, a fraction strictly between 0 and 1.

Each species settles at the density that minimises its free energy, ρ* = max(0, −α/β). The stiffness of each condensate is ρ*/m. A vortex with winding 2π in the electron condensate alone then carries the flux Φ₀·f, where

f = (ρe*/me) / (ρe*/me + ρp*/mp).

The result is 0 < f < 1. A vortex in the proton condensate alone carries the rest, Φ₀·(1 − f), which is also strictly between 0 and Φ₀. An ordinary superconductor has one condensate, so its elementary vortex always carries exactly one flux quantum. Here no single-species vortex carries a whole quantum.

## How it follows from the hypothesis
1. With β > 0, GLCondensed α β forces α < 0. Suppose α ≥ 0. Then for every σ ≥ 0, f(σ) = ασ + (β/2)σ² ≥ 0 = f(0). So ρ = 0 is a minimiser, which contradicts the species being condensed (`neg_of_condensed`).
2. When α < 0 and β > 0, the equilibrium density max(0, −α/β) is strictly positive (`eqDensity_pos`).
3. The hypothesis says electrons and protons are both condensed at the same (P, T). By steps 1 and 2, both stiffnesses are positive: a = ρe*/me > 0 and b = ρp*/mp > 0. For b this uses mp > me > 0.
4. Whenever a > 0 and b > 0, the fraction a/(a+b) is above 0 and below 1. The same (P, T) also meets the megabar, positive-temperature, liquid and metallic conditions.
5. The converse also holds (`reverse`). If f lies in (0,1), neither density can be zero: a zero electron density gives f = 0, and a zero proton density gives f = a/a = 1. A positive density forces α < 0. With β > 0, the free energy at σ = −α/β is −α²/(2β) < 0, so the species is condensed.

## Why the hypothesis is needed
The fraction lies strictly inside (0,1) only when both condensates exist at the same time. If either one is missing, f is 0 or 1, so a single-species vortex carries the whole quantum or none of it. The theorem `needs` gives a world where hydrogen is never liquid at any pressure, so Result fails there. `reverse` shows that Result implies the full hypothesis. So the fractional flux is exactly as strong as the claim of a two-component superconducting liquid.

```lean
/-- Equilibrium (free-energy minimising) superfluid density of a GL condensate. -/
def eqDensity (α β : ℝ) : ℝ := max 0 (-α / β)

/-- Fraction of the flux quantum carried by a vortex with 2π winding in the
    electron condensate only: the electron share of the total phase stiffness
    ρ/m of the two charged condensates. -/
def electronFluxFraction (w : World) (P T : ℝ) : ℝ :=
  (eqDensity (w.αe P T) (w.βe P T) / w.me) /
    (eqDensity (w.αe P T) (w.βe P T) / w.me + eqDensity (w.αp P T) (w.βp P T) / w.mp)

def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    0 < electronFluxFraction w P T ∧ electronFluxFraction w P T < 1
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH (NO, borderline).** In Lean, Result only says that a ratio of numbers, a/(a+b) with a = ρe*/me and b = ρp*/mp, lies strictly between 0 and 1, plus the liquid and metallic flags. The English goes further and claims physics: that a vortex with 2π winding in the electron condensate alone "carries the flux Φ₀·f". The theorem says nothing about flux. That link is asserted only in a docstring and the name `electronFluxFraction`, so the physics content comes from the naming, not from anything proved. The English also states the proton-vortex result Φ₀(1−f) and the claim that "no single-species vortex carries a whole quantum", neither of which is in Result. One more point: the stiffness ρ/m matches the textbook formula only because both species have charge of size e, and the model never states that. The algebra lines up with Result, but the physical claims go beyond it.
- **FROM_WILD (NO).** Result is the hypothesis restated. The proof only uses this: "both GL condensates have α<0" ⇔ "both equilibrium densities are positive" ⇔ "a/(a+b) ∈ (0,1) for positive a and b". The writeup's own `reverse` theorem shows Result ⇔ Hypothesis, so it is the same condition with a new label. The "wild" part, that hydrogen is a liquid metal at megabar pressure, enters only as the uninterpreted predicates `isLiquid` and `isMetal`, which are passed straight through. The "need" shown by `needs` comes from setting `isLiquid := False`, which says nothing physical. What remains is the known fact that a vortex in one component of a two-component condensate carries fractional flux. That fact applies to any two-component charged condensate and does not depend on hydrogen being metallic, liquid or under megabar pressure.
- **NOVELTY (KNOWN).** This is the main known consequence of the source papers. Babaev (2002) showed that vortices in two-gap superconductors carry arbitrary fractions of a flux quantum, given by the stiffness ratio. Babaev, Sudbø and Ashcroft (2004) and Babaev and Ashcroft (Nature Physics 2007) applied this to liquid metallic hydrogen with electronic and protonic Cooper pairs. Later papers study how these vortices could be stabilised and detected in that system.
  - Search: "Babaev fractional flux quanta vortices liquid metallic hydrogen two-component superconductor"
  - [Babaev, Vortices with fractional flux in two-gap superconductors (cond-mat/0111192)](https://arxiv.org/pdf/cond-mat/0111192)
  - [Babaev–Sudbø–Ashcroft (cond-mat/0410408)](https://pdf.arxiv.org/pdf/cond-mat/0410408)
  - [Nature Physics vol. 3 issue 8 (Babaev & Ashcroft, fractional quantization in metallic hydrogen)](https://www.nature.com/nphys/volumes/3/issues/8)
  - [Silaev, Stable fractional flux vortices in two-component superconductors / metallic hydrogen (1008.1194)](https://arxiv.org/pdf/1008.1194)
  - [Babaev et al., Magnetic field delocalization and flux inversion in fractional vortices (0903.3339)](https://arxiv.org/pdf/0903.3339)
- **Verdict:** not worth keeping. It restates the hypothesis in different words, the physics comes from the naming, and the result is already in the cited literature.
