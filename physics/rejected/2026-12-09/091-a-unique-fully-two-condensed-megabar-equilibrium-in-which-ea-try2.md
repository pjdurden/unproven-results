# A unique fully two-condensed megabar equilibrium in which each species carries a fractional share of the London weight

- Hypothesis: #91 Metallic hydrogen is a superconducting superfluid ([file](../../hypotheses/091-metallic-hydrogen-is-a-superconducting-superfluid.md), [Lean](../../formal/H091.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [091-a-unique-fully-two-condensed-megabar-equilibrium-in-which-ea-try2.lean](091-a-unique-fully-two-condensed-megabar-equilibrium-in-which-ea-try2.lean)

## Result
For any World that satisfies the hypothesis, there is a state with P ≥ 10¹¹ Pa and T > 0 where the following hold.

1. The total homogeneous Ginzburg–Landau energy of the electron and proton condensates has exactly one minimiser on the closed quadrant ρe ≥ 0, ρp ≥ 0. Every other point of the quadrant has strictly higher energy.
2. That minimiser lies strictly inside the quadrant, so ρe > 0 and ρp > 0.
3. Take the London weights ρe/me and ρp/mp. The electron share, (ρe/me)/(ρe/me + ρp/mp), is strictly between 0 and 1. The proton share, (ρp/mp)/(ρp/mp + ρe/me), is also strictly between 0 and 1.

In the two-component London picture, these shares are the fractions of the flux quantum carried by a vortex that winds only the electron phase or only the proton phase. The Lean statement does not mention vortices or flux. It states only the bounds on the two weight ratios.

## How it follows from the hypothesis
1. The hypothesis gives a state (P, T) with P ≥ 10¹¹ and T > 0 where both species are condensed in the GL sense (lemma `alpha_neg`).
2. Condensation means some σ ≥ 0 has glFree α β σ < glFree α β 0 = 0. If α ≥ 0, then ασ ≥ 0 and (β/2)σ² ≥ 0, which is a contradiction. So αe < 0 and αp < 0 at that state.
3. Because β > 0, the candidate densities ρ* = −α/β are strictly positive for both species.
4. Completing the square gives the identity glFree α β σ − glFree α β ρ* = (β/2)(σ − ρ*)² (lemma `gl_sq`, proved by a linear combination using (α/β)·β = α).
5. Suppose (σe, σp) is in the quadrant and differs from (ρe*, ρp*) in at least one coordinate. Both square terms are ≥ 0, and the term for the coordinate that differs is > 0. So the total energy is strictly higher there. This gives uniqueness and strictness.
6. The masses are positive (me > 0 and mp > me), so both London weights are positive. For a, b > 0, a/(a+b) lies in (0,1) (lemma `frac_bounds`). Applying this in both orders gives the two shares.

## Why the hypothesis is needed
Take a World where the electrons are not condensed (αe = 1) and everything else is the same. Suppose some (ρe, ρp) with ρe > 0 were a strict unique minimiser. The point (0, ρp) would then have strictly higher energy. That would require ρe + ρe²/2 < 0, which is impossible for ρe > 0. So the Result fails (`needs`). The conclusion depends on both species being condensed at the same megabar state, which is the central claim of the hypothesis. The Result does not mention liquidity or metallicity. It is therefore not a restatement of the hypothesis.

```lean
/-- Total homogeneous GL free energy of the electron and proton condensates at (P, T). -/
def twoFree (w : World) (P T ρe ρp : ℝ) : ℝ :=
  glFree (w.αe P T) (w.βe P T) ρe + glFree (w.αp P T) (w.βp P T) ρp

/-- Share of a London weight `a` in the total `a + b`. -/
def fluxFraction (a b : ℝ) : ℝ := a / (a + b)

def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧
    ∃ ρe ρp : ℝ, 0 < ρe ∧ 0 < ρp ∧
      (∀ σe σp : ℝ, 0 ≤ σe → 0 ≤ σp → (σe ≠ ρe ∨ σp ≠ ρp) →
        twoFree w P T ρe ρp < twoFree w P T σe σp) ∧
      0 < fluxFraction (ρe / w.me) (ρp / w.mp) ∧
      fluxFraction (ρe / w.me) (ρp / w.mp) < 1 ∧
      0 < fluxFraction (ρp / w.mp) (ρe / w.me) ∧
      fluxFraction (ρp / w.mp) (ρe / w.me) < 1
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH.** The English describes Result accurately. Result says every other point of the closed quadrant has strictly higher energy than (ρe, ρp). That is exactly "a unique minimiser that is strictly lower than everywhere else." Result also requires ρe > 0 and ρp > 0 and puts both `fluxFraction` values strictly between 0 and 1. The English's comment on vortices and flux quanta is labelled as interpretation, and it admits that Lean never mentions vortices.

**FROM_WILD.** The wild parts of the hypothesis are that the hydrogen is a liquid, that it is a metal, and that both condensates exist together. Result does not use liquidity or metallicity at all. From condensation it takes only one thing: αe < 0 and αp < 0 at some megabar state. The rest is standard mathematics:
- Completing the square for a quartic Ginzburg–Landau (GL) free energy with β > 0 gives the unique minimiser ρ* = −α/β.
- The two free energies are separate by construction (the World structure says the condensates couple only through the gauge field), so the two-species minimiser is just the two one-species minimisers side by side.
- For any a, b > 0, a/(a+b) lies in (0,1). That is all the flux-fraction claim says.

So Result just unpacks the GL definition of `GLCondensed` plus algebra. Its "physics" content is the assumption that both species are condensed, carried over unchanged. The `needs` counterexample only shows that α < 0 is required. It does not show that the wild physics does any work. Result is a special case or restatement of the hypothesis, not a consequence of it.

**NOVELTY.** Fractional flux carried by single-phase vortices in two-component (electron–proton) superconductors such as liquid metallic hydrogen is well-known Babaev theory. The fraction is |ψe|²/me divided by the sum of both such terms, which is exactly `fluxFraction`. Sources:
- Babaev, "Vortices with fractional flux in two-gap superconductors…": https://arxiv.org/pdf/cond-mat/0111192
- Babaev, Phys. Rev. Lett. paper on two-component hydrogen: https://arxiv.org/pdf/cond-mat/0201547v5
- Babaev, Jäykkä, Speight, "Magnetic field delocalization and flux inversion in fractional vortices": https://arxiv.org/pdf/0903.3339
- Silaev, "Stable fractional flux vortices… in two-component superconductors": https://arxiv.org/pdf/1008.1194
- Earlier Babaev work on hydrogen and its alloys: https://web3.arxiv.org/pdf/cond-mat/0507605
- Liquid metallic deuterium paper: https://www.arxiv.org/pdf/1403.3373

The unique homogeneous minimiser ρ = −α/β is textbook GL theory.

Verdict: discard.
