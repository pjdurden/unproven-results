# Megabar liquid metallic hydrogen has a unique two-condensate ground state whose neutral mode is softer than either component

- Hypothesis: #91 Metallic hydrogen is a superconducting superfluid ([file](../../hypotheses/091-metallic-hydrogen-is-a-superconducting-superfluid.md), [Lean](../../formal/H091.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [091-megabar-liquid-metallic-hydrogen-has-a-unique-two-condensate-try2.lean](091-megabar-liquid-metallic-hydrogen-has-a-unique-two-condensate-try2.lean)

## Result
Suppose hydrogen is a metallic liquid at some state with P ≥ 1 Mbar and T > 0. Then at that state the following hold.

1. The joint homogeneous Ginzburg–Landau free energy F(x, y) = f_e(x) + f_p(y) has exactly one global minimiser (ρe, ρp) on the closed quadrant x, y ≥ 0. Every other admissible pair of densities has strictly higher free energy.
2. At that minimiser both densities are strictly positive.
3. Let a = ρe/me and b = ρp/mp. The neutral (gauge-decoupled, superfluid) phase stiffness G = ab/(a+b) is strictly positive. It is also strictly smaller than both the electronic stiffness a and the protonic stiffness b.

So the superfluid mode exists. It is also limited by both species: neither condensate alone sets its stiffness, and it is always softer than the softer of the two.

## How it follows from the hypothesis
1. A condensed species with β > 0 must have α < 0. If α ≥ 0, then f(σ) − f(0) = ασ + (β/2)σ² ≥ 0 for every σ ≥ 0. That makes ρ = 0 a minimiser, which contradicts the definition of being condensed.
2. When α < 0, set ρ* = −α/β > 0. For every σ, f(σ) = f(ρ*) + (β/2)(σ − ρ*)². This holds because the difference between the two sides is (α + βρ*)(σ − ρ*), and α + βρ* = 0.
3. The hypothesis says both electrons and protons are condensed at the same megabar liquid-metal state. Step 2 therefore gives ρe > 0 and ρp > 0, and F(x, y) = F(ρe, ρp) + (βe/2)(x − ρe)² + (βp/2)(y − ρp)². If x ≠ ρe or y ≠ ρp, one squared term is strictly positive and the other is nonnegative, so F(x, y) is strictly larger. This proves both uniqueness and strictness.
4. The mass ordering me < mp gives mp > 0. Together with ρe, ρp > 0 this gives a, b > 0. Then G > 0. Also G < a, because ab < a(a + b) is the same as a² > 0. By symmetry, G < b.

## Why the hypothesis is needed
The rest of the World structure does not force any of this. Consider a World where the protons are never liquid, so the megabar liquid-metal state never exists. There the Result has no witness and fails (`needs`). The two-component ground state and its finite, positive neutral stiffness come entirely from the claim that electrons and protons are condensed together in a megabar metallic liquid.

```lean
/-- Joint homogeneous GL free energy of the electron and proton condensates. -/
def F2 (w : World) (P T x y : ℝ) : ℝ :=
  glFree (w.αe P T) (w.βe P T) x + glFree (w.αp P T) (w.βp P T) y

/-- Phase stiffness of the neutral (gauge-decoupled, superfluid) mode of a
    two-component charged condensate with component stiffnesses ρe/me and ρp/mp. -/
def neutralStiffness (me mp ρe ρp : ℝ) : ℝ :=
  (ρe / me) * (ρp / mp) / (ρe / me + ρp / mp)

def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    ∃ ρe ρp : ℝ, 0 < ρe ∧ 0 < ρp ∧
      (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x ≠ ρe ∨ y ≠ ρp) →
        F2 w P T ρe ρp < F2 w P T x y) ∧
      0 < neutralStiffness w.me w.mp ρe ρp ∧
      neutralStiffness w.me w.mp ρe ρp < ρe / w.me ∧
      neutralStiffness w.me w.mp ρe ρp < ρp / w.mp
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH fails because of the quantifiers.** The English says "Suppose hydrogen is a metallic liquid at some state with P ≥ 1 Mbar and T > 0. Then *at that state*…", and the headline says "Megabar liquid metallic hydrogen has…". Both read as a claim about every megabar liquid-metal state. `Result` only says such a state exists, and it gets that state from the Hypothesis. As written, the English is false: a liquid-metal state where α_e ≥ 0 has no positive minimiser. The conditional framing also hides the real premise, which is that both species are condensed. The "Why the hypothesis is needed" section makes this worse. It describes the hypothesis as being about a liquid-metal state existing, when it is really about two condensates existing together.
- **FROM_WILD fails because everything after the witness is textbook algebra.**
  - For a quadratic f(ρ) = αρ + (β/2)ρ² with β > 0, "ρ = 0 is not a minimiser" just means α < 0. The minimum is then at ρ* = −α/β, by completing the square.
  - The free energies are separable, so the joint minimiser is unique.
  - The series combination ab/(a+b) is positive and smaller than both a and b. That is the harmonic-mean / series-springs inequality.
  - The wild content (pressure, liquidity, metallicity, real hydrogen) is only passed along as a witness. The GL coefficients are free functions, so `GLCondensed` for both species is all that gets used. The Result is basically the Hypothesis restated, plus a fact about quadratics, plus a fact about harmonic means.
  - Nothing physical is derived. There is no Tc, no mass-ratio consequence beyond positivity, and nothing about the "magnetic field turns it into a superfluid" prediction.
- **NOVELTY: KNOWN.** The neutral-mode stiffness ρ₁ρ₂/(ρ₁+ρ₂) for U(1)×U(1) charged condensates is Babaev's 2002 result. It is used for metallic hydrogen in Babaev–Sudbø–Ashcroft (2004) and in the papers that followed. The search found no source using the exact ρe/ρp notation, but the form matches.
- **Verdict: not worth keeping.** It is trivial and decorative, and the English overstates it.

Sources:
- [Babaev, Sudbø, Ashcroft, cond-mat/0410408](https://arxiv.org/abs/cond-mat/0410408) ([pdf](https://pdf.arxiv.org/pdf/cond-mat/0410408))
- [Babaev 2002, massless neutral bosons in U(1)×U(1) superconductors, cond-mat/0201488](https://arxiv.org/pdf/cond-mat/0201488)
- [Smørgrav et al., N-component London superconductor, cond-mat/0411761](https://arxiv.org/pdf/cond-mat/0411761)
- [cond-mat/0411031](https://arxiv.org/abs/cond-mat/0411031)
- [Rotational response of metallic H/D, arXiv 0706.2411](https://br.arxiv.org/pdf/0706.2411)
- [APS MAR 2008 abstract, London law violation](https://meetings-archive.aps.org/mar/2008/l40/6)
- [arXiv 0903.3339](https://web3.arxiv.org/pdf/0903.3339)
- [arXiv 1006.3311, metallic superfluid and charge-4e states](https://arxiv.org/pdf/1006.3311)
