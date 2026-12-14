# In megabar liquid hydrogen, only vortices whose electron and proton windings cancel have finite energy, and the leftover neutral stiffness is softer than either condensate

- Hypothesis: #91 Metallic hydrogen is a superconducting superfluid ([file](../../hypotheses/091-metallic-hydrogen-is-a-superconducting-superfluid.md), [Lean](../../formal/H091.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [091-in-megabar-liquid-hydrogen-only-vortices-whose-electron-and-try3.lean](091-in-megabar-liquid-hydrogen-only-vortices-whose-electron-and-try3.lean)

## Result
Take the equilibrium Ginzburg–Landau densities ρe and ρp of the two condensates in a megabar metallic liquid state of hydrogen. Define the London stiffnesses a = ρe/me and b = ρp/mp, and the neutral stiffness κ = ab/(a+b).

For a vortex with electron-pair winding ne and proton-pair winding np, the far-field gradient energy coefficient is

E(Φ) = a(ne+Φ)² + b(np−Φ)²

where Φ is the enclosed flux in units of h/2e. In this state:

1. κ > 0, κ < ρe/me and κ < ρp/mp. The neutral mode is strictly softer than either condensate on its own.
2. For every integer pair (ne, np), no flux Φ gives E(Φ) below κ(ne+np)². Some flux reaches exactly that value. So, after the magnetic field relaxes as far as it can, the energy per unit length of the vortex is κ(ne+np)² ln(R/ξ).
3. That leftover coefficient is zero exactly when ne + np = 0.

So every vortex except the composite ones with ne = −np has an energy that grows logarithmically with system size. The size of that growth is set by κ, which no applied field can remove.

## How it follows from the hypothesis
1. `alpha_neg`: since β > 0, a condensed species must have α < 0. If α ≥ 0, then f(σ) = ασ + (β/2)σ² ≥ 0 = f(0) for all σ ≥ 0, so ρ = 0 would be a minimiser, which contradicts condensation.
2. `gl_min` and `gl_eq`: when α < 0, ρ = −α/β > 0, and f(σ) − f(ρ) = (β/2)(σ−ρ)² ≥ 0. So ρ is the equilibrium density. This applies to electrons and to protons at the megabar, liquid, metallic point that the hypothesis provides.
3. Since me > 0 and mp > me > 0, both stiffnesses a = ρe/me and b = ρp/mp are strictly positive.
4. `vortex_all`, part 1: κ(a+b) = ab. Assuming κ ≥ a would give a² + ab ≤ ab, which is impossible, so κ < a. The same argument gives κ < b.
5. `vortex_lb`: the identity (a+b)E(Φ) − ab(ne+np)² = ((a+b)Φ + a·ne − b·np)² ≥ 0. Dividing by a+b > 0 gives the lower bound κ(ne+np)².
6. Attainment: choose Φ with (a+b)Φ = b·np − a·ne. A `linear_combination` shows (a+b)(E(Φ) − κ(ne+np)²) = 0, and since a+b ≠ 0 the bound is reached.
7. Because κ > 0, κ(ne+np)² = 0 holds exactly when ne + np = 0 as real numbers. Casting back gives ne + np = 0 as integers.

## Why the hypothesis is needed
The Result asserts a pressure of at least 10¹¹ Pa and a positive temperature at which hydrogen is a metallic liquid, with both species having strictly positive equilibrium densities. If either condensate is missing (α ≥ 0), its stiffness is zero and κ is not positive, so the energy-hierarchy statement fails. In a world where megabar hydrogen is never liquid, the Result fails outright. `needs` builds such a world: the GL coefficients are the same as in `sat`, but `isLiquid` is always false.

```lean
/-- Neutral (gauge-invariant, "superfluid") stiffness of two London stiffnesses `a`, `b`. -/
def neutralStiff (a b : ℝ) : ℝ := a * b / (a + b)

/-- Far-field gradient-energy coefficient of a vortex with electron-pair winding `ne`,
    proton-pair winding `np` and enclosed flux `Φ` (units of h/2e); `a = ρe/me`, `b = ρp/mp`. -/
def vortexEnergy (a b : ℝ) (ne np : ℤ) (Φ : ℝ) : ℝ :=
  a * ((ne : ℝ) + Φ) ^ 2 + b * ((np : ℝ) - Φ) ^ 2

def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    ∃ ρe ρp : ℝ, 0 < ρe ∧ 0 < ρp ∧
      (∀ σ : ℝ, 0 ≤ σ → glFree (w.αe P T) (w.βe P T) ρe ≤ glFree (w.αe P T) (w.βe P T) σ) ∧
      (∀ σ : ℝ, 0 ≤ σ → glFree (w.αp P T) (w.βp P T) ρp ≤ glFree (w.αp P T) (w.βp P T) σ) ∧
      0 < neutralStiff (ρe / w.me) (ρp / w.mp) ∧
      neutralStiff (ρe / w.me) (ρp / w.mp) < ρe / w.me ∧
      neutralStiff (ρe / w.me) (ρp / w.mp) < ρp / w.mp ∧
      ∀ ne np : ℤ,
        (∀ Φ : ℝ, neutralStiff (ρe / w.me) (ρp / w.mp) * ((ne : ℝ) + np) ^ 2
            ≤ vortexEnergy (ρe / w.me) (ρp / w.mp) ne np Φ) ∧
        (∃ Φ : ℝ, vortexEnergy (ρe / w.me) (ρp / w.mp) ne np Φ
            = neutralStiff (ρe / w.me) (ρp / w.mp) * ((ne : ℝ) + np) ^ 2) ∧
        (neutralStiff (ρe / w.me) (ρp / w.mp) * ((ne : ℝ) + np) ^ 2 = 0 ↔ ne + np = 0)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**MATCH.** The English says more than the Lean `Result` proves, in three places.
- The English says the vortex energy per unit length is κ(ne+np)² ln(R/ξ). `Result` proves nothing about a logarithm, a system size R, a core size ξ, or energy per unit length. It only gives an algebraic minimum over Φ of a quadratic form.
- The English says only vortices with ne = −np "have finite energy". `Result` only says the coefficient κ(ne+np)² is zero exactly when ne + np = 0. Getting from that to finite or divergent energy needs the far-field log integral, which is not formalized.
- The English says no applied field can remove κ. `Result` minimizes over a free scalar Φ, the enclosed flux. It does not model an applied field, the Maxwell term, or flux quantization.

Smaller issues:
- `Result` takes Φ as a free real number, with no constraint linking it to the gauge field.
- The sign convention, +Φ for electron pairs and −Φ for proton pairs, is built into the definition rather than derived.
- `isLiquid` and `isMetal` are uninterpreted predicates. "Megabar metallic liquid hydrogen" in `Result` is just those labels carried over from the hypothesis.

**FROM_WILD.** All the real content is elementary algebra:
- the minimum of a ψ⁴ Ginzburg–Landau potential, ρ = −α/β;
- completing the square in Φ, giving a(ne+Φ)² + b(np−Φ)² ≥ ab/(a+b)·(ne+np)²;
- ab/(a+b) < min(a, b) for any positive a and b.

The hypothesis is used only to say that two numbers αe and αp are negative, so that both densities are positive. The "wild" physics (megabar pressure, liquid state, metallic state, superconductivity plus superfluidity) enters only as opaque labels and the bound 1e11 ≤ P, passed through unchanged. Any model with two positive stiffnesses gives the same result, whether that is a two-band superconductor, a ³He–⁴He mixture, or a two-component BEC. The `needs` witness only makes isLiquid false. It shows that the labels are needed, not the physics. This is decorative use, so the answer is NO.

**NOVELTY.** This is textbook material for two-component London and Ginzburg–Landau models, and it comes from the same authors as the hypothesis:
- Babaev 2002, PRL 89 067001, on fractional-flux vortices with log-divergent energy and the neutral (relative-phase) mode;
- Babaev, Sudbø and Ashcroft, Nature 431, 666 (2004), with the composite flux line that can split into two elementary vortices with a logarithmic interaction ([cond-mat/0410408](https://pdf.arxiv.org/pdf/cond-mat/0410408));
- [cond-mat/0411031](https://web3.arxiv.org/pdf/cond-mat/0411031), which says individual fractional vortices have log-divergent energy and bound composites carrying a full flux quantum are finite;
- [arXiv:0903.3339](https://arxiv.org/pdf/0903.3339), on field delocalization in fractional vortices.

In those papers the neutral-mode stiffness ρ₁ρ₂/(ρ₁+ρ₂) is the standard coefficient of the log term. One mismatch with the literature: there, the finite-energy composite has equal windings (one flux quantum) for the electron–proton system. Here it is written as ne = −np only because of the chosen sign convention.

Search used: "Babaev metallic hydrogen two-component vortices fractional flux logarithmic energy neutral mode stiffness". Results also included [arXiv:1008.1194](https://pdf.arxiv.org/pdf/1008.1194) (Silaev) and the [Nature Physics vol. 3 issue 8](https://www.nature.com/nphys/volumes/3/issues/8) summary.

**Verdict:** don't keep it. The English overclaims, the result is basic algebra with decorative physics labels, and the physics is already published by the hypothesis's own authors.
