# Two-state interference in a closed universe always has full contrast and fringes locked to phase 0 or π

- Hypothesis: #22 A closed universe has only one quantum state ([file](../../hypotheses/022-a-closed-universe-has-only-one-quantum-state.md), [Lean](../../formal/H022.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [022-two-state-interference-in-a-closed-universe-always-has-full-try3.lean](022-two-state-interference-in-a-closed-universe-always-has-full-try3.lean)

## Result
Take any two prepared closed-universe states |a⟩ and |b⟩ and interfere them as |a⟩ + z|b⟩, where z = r e^{iφ} is any complex relative amplitude. The squared norm of this superposition is ⟨a|a⟩ + z̄⟨a|b⟩ + z⟨b|a⟩ + |z|²⟨b|b⟩. It always equals

  ⟨a|a⟩ + |z|²⟨b|b⟩ + 2 Re(z) g

for a single real number g with g² = ⟨a|a⟩⟨b|b⟩. Two consequences follow.

1. **Full visibility.** The fringe amplitude |g| equals √(⟨a|a⟩⟨b|b⟩). This is the largest value Cauchy–Schwarz allows, so every interferometer built from closed-universe preparations has full contrast.
2. **No fringe offset.** The squared norm depends on the relative phase only through r cos φ. It never has a sin φ term. So for any choice of states, the bright and dark fringes always sit at φ = 0 or φ = π. In particular, |a⟩ + i|b⟩ never interferes: its squared norm is ⟨a|a⟩ + ⟨b|b⟩.

## How it follows from the hypothesis
1. Lemma `det_zero_of_rank_le_one`: a 2×2 matrix over a field with rank ≤ 1 has determinant 0. If the determinant were nonzero, the matrix would be invertible and would have rank 2.
2. Apply clause (ii) to the pair (a, b). The complex 2×2 Gram determinant vanishes: G_aa G_bb − G_ab G_ba = 0. The Lean proof uses the real part of this equation.
3. Apply clause (iii) to the same pair. The real Gram determinant vanishes: Re G_aa Re G_bb − Re G_ab Re G_ba = 0.
4. Positive semidefiniteness of G makes G Hermitian. So the diagonal entries are real, Re G_ba = Re G_ab, and Im G_ba = −Im G_ab.
5. Subtract step 3 from step 2 and use step 4. What remains is (Im G_ab)² = 0, so G_ab = G_ba = x for a real number x.
6. Step 3 then gives x² = G_aa G_bb. Set g = x. In the superposition's squared norm, z̄x + zx = 2 Re(z) x, which gives the stated formula.

## Why the hypothesis is needed
Each half of the result rests on its own wild clause:
- Full visibility comes from clause (ii), one-dimensionality.
- The missing sin φ term comes from clause (iii), reality.

A positive semidefinite inner product on its own gives neither. Here is a world where the result fails:
- The world is complex one-dimensional, but state 1 is i times state 0, so G_01 = −i.
- The superposition |0⟩ + i|1⟩ then has squared norm 0. It is a perfect dark fringe at φ = π/2.
- The formula predicts 2, because Re(i) = 0.
- Its perturbative sector is the same infinite orthonormal family as in the hypothesis's example world.

```lean
/-- Squared norm of the superposition |a⟩ + z|b⟩ under the inner product `G`
  (linear in the first slot, antilinear in the second). -/
def superNorm (G : ℕ → ℕ → ℂ) (a b : ℕ) (z : ℂ) : ℂ :=
  G a a + starRingEnd ℂ z * G a b + z * G b a + z * starRingEnd ℂ z * G b b

/-- Every two-state interferometer has a real fringe coefficient `g` of maximal size
  (`g² = ‖a‖²‖b‖²`), and the squared norm of `|a⟩ + z|b⟩` depends on the phase of `z`
  only through `Re z`. -/
def Result (w : World) : Prop :=
  ∀ a b : ℕ, ∃ g : ℝ, (g : ℂ) ^ 2 = w.G a a * w.G b b ∧
    ∀ z : ℂ, superNorm w.G a b z =
      w.G a a + z * starRingEnd ℂ z * w.G b b + 2 * (z.re : ℂ) * g
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim matches `Result`. For each pair (a, b) there is a real g with g² = G_aa·G_bb, and ‖a + z b‖² = G_aa + |z|²G_bb + 2 Re(z) g. Three points in the English go slightly beyond what `Result` literally says, but all are harmless. "Full visibility" reads |g| as √(G_aa G_bb), which needs G_aa, G_bb ≥ 0; that comes from the PSD assumption in `World`, not from `Result`. The "fringes locked to 0 or π" wording and the |a⟩ + i|b⟩ example are direct readings of the formula. Nothing material is overclaimed.
- **FROM_WILD: NO. The result restates the hypothesis for two states.** Clauses (ii) and (iii) together say every prepared state is a real multiple of one fixed state, |a⟩ = α|ψ⟩ and |b⟩ = β|ψ⟩ with α, β real. Then G_ab = αβ⟨ψ|ψ⟩ is real and G_ab² = G_aa G_bb right away. The "interferometer" formula is just ‖a + z b‖² written out for that 2×2 real Gram matrix with zero determinant. The Lean proof shows this: apply (ii) and (iii) at k = 2, take two determinants, subtract. Nothing beyond the k = 2 case is used, and the physics framing (full contrast, no sin φ term) adds no content. The counterexample in "why the hypothesis is needed" only shows that clause (iii) is independent. It doesn't make the consequence deep.
- **The physics claim doesn't hold up.** HUZ's point is that the fundamental closed-universe Hilbert space is one-dimensional. "Interfering two preparations" there is not an operation anyone can perform: |a⟩ + z|b⟩ is just (α + zβ)|ψ⟩, and its norm is unobservable because there is nothing to compare it with and no observer outside. HUZ recover nontrivial physics only for an observer-relative effective theory, where this result says nothing. So "every interferometer has full contrast" is a statement about inner products of proportional vectors, not a prediction.
- **Novelty.** HUZ state outright that the space is one-dimensional and real, so all prepared states are real multiples of each other. Real, Cauchy–Schwarz-saturating overlaps are the definition of that, not a new corollary. I found no separate statement of the "interferometer" version, but it is a triviality, not an undiscovered result.
- **Searches.** One search: "Harlow Usatyuk Zhao closed universe one-dimensional Hilbert space real interference observer".
- **Verdict.** Not worth keeping. It is a decorative two-state instance of the hypothesis.

Sources:
- [arXiv 2501.02359 (HUZ)](https://arxiv.org/html/2501.02359v2)
- [JHEP 02 (2026) 108](https://link.springer.com/article/10.1007/JHEP02(2026)108)
- [arXiv 2503.09681, On observers in holographic maps](https://arxiv.org/html/2503.09681v1)
- [Quanta Magazine coverage](https://www.quantamagazine.org/cosmic-paradox-reveals-the-awful-consequence-of-an-observer-free-universe-20251119/)
