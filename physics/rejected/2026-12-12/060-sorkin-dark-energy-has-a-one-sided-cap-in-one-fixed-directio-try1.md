# Sorkin dark energy has a one-sided cap: in one fixed direction it never exceeds 10 ρ_M √V

- Hypothesis: #60 The cosmological constant fluctuates ([file](../../hypotheses/060-the-cosmological-constant-fluctuates.md), [Lean](../../formal/H060.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [060-sorkin-dark-energy-has-a-one-sided-cap-in-one-fixed-directio-try1.lean](060-sorkin-dark-energy-has-a-one-sided-cap-in-one-fixed-directio-try1.lean)

## Result

There is a sign s ∈ {+1, −1} that is fixed for the whole cosmic history. Almost surely, at every epoch k, whenever the dark energy points in the direction −s (that is, s·ρ_Λ < 0), its size obeys

  ρ_Λ(k)² ≤ 100 · V(k) · ρ_M(k)²,  i.e. |ρ_Λ(k)| ≤ 10 ρ_M(k) √V(k).

In one direction, then, the fluctuating cosmological constant has a cap that depends only on the ambient density and the volume of the causal past. Under FRW scaling, ρ_M √V is of order one in Planck units, so the cap is about a fixed number of Planck densities. The other direction has no such cap. The asymmetry exists because the number of spacetime atoms can be arbitrarily large but never negative. This rules out a dark-energy model whose excursions are symmetric and unbounded in both directions.

## How it follows from the hypothesis

1. Part (1) of the hypothesis says that, almost surely, ρ_Λ(k) = α·x with x = (N − V)/V, where N = cnt k ω is a count of atoms.
2. Since N ≥ 0 and V > 0, x = N/V − 1 ≥ −1 (`fl_floor`).
3. The upper half of part (2) gives α²/V ≤ 100 ρ_M². Multiplying by V > 0 gives α² ≤ 100 V ρ_M² (`fl_alpha`).
4. Case α > 0, with s = +1. Suppose ρ_Λ = αx < 0. Then α(x+1) ≥ 0, so −α ≤ αx < 0, and therefore (αx)² ≤ α² (`fl_pos_case`).
5. Case α < 0, with s = −1. Suppose ρ_Λ = αx > 0. Then (−α)(x+1) ≥ 0, so 0 < αx ≤ −α, and again (αx)² ≤ α² (`fl_neg_case`).
6. Combining step 4 or step 5 with step 3 gives ρ_Λ² ≤ 100 V ρ_M², almost surely at each epoch. Because α ≠ 0 is a single constant, the sign s is the same at every epoch.

## Why the hypothesis is needed

Take a world with the same FRW cosmology and Poisson sprinkling, but with deterministic dark energy: ρ_Λ = +20 at epoch 0 and −20 at every later epoch. In this world V ρ_M² = 1, so the cap is 100, while ρ_Λ² = 400.
- With s = +1, epoch 1 breaks the bound.
- With s = −1, epoch 0 breaks it.

In each case the bound fails for every history. Result would then require an empty set to have probability one, which is impossible because cylinder sets have positive probability. The cap exists only because part (1) ties ρ_Λ to a non-negative atom count and part (2) limits the size of the coupling.

```lean
open MeasureTheory

def Result (w : World) : Prop :=
  ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ k, ∀ᵐ ω ∂w.P,
    s * w.rhoL k ω < 0 → w.rhoL k ω ^ 2 ≤ 100 * w.V k * w.rhoM k ^ 2
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The headline and the first paragraph match the Lean `Result`. There is a fixed sign s ∈ {±1}, and almost surely at every k, s·ρ_Λ < 0 implies ρ_Λ² ≤ 100·V·ρ_M². But the English then claims more than `Result` proves:
  - "The other direction has no such cap" is not proven. `Result` says nothing about the s·ρ_Λ > 0 side, and it doesn't show the cap fails there.
  - "This rules out a dark-energy model whose excursions are symmetric and unbounded in both directions" is an interpretation added on top. It is not a statement of `Result`.
  - Because of these extra claims, and the rule that unsure means NO, MATCH is NO.
- **FROM_WILD:** The conclusion is elementary algebra on assumptions that were put in by hand.
  - (a) x = N/V − 1 ≥ −1 holds only because a count is a natural number. That comes from the modelling (`cnt : ℕ`), not from the physics claim.
  - (b) α² ≤ 100·V·ρ_M² is just the upper half of the hypothesis's own amplitude clause (2), multiplied by V.
  - (c) Then |αx| ≤ |α| whenever αx has the sign of −α.
  - The wild content ("dark energy is Poisson noise of spacetime atoms") enters only through the template ρ_Λ = α(N−V)/V. The result is a general fact: the relative fluctuation of any non-negative random variable is bounded below by −1. It would hold for any count-based or positive-quantity model. The sign-change clause (3) isn't used at all.
  - The cap is also physically empty. Under FRW scaling, ρ_M√V ~ O(1) in Planck units, so the "cap" is about 10 Planck densities. That is roughly 10^122 times the observed value, so it rules out nothing observable.
  - The "Why the hypothesis is needed" counterexample only shows that `Result` isn't a tautology. It doesn't show the bound has anything to do with the wild part.
- **NOVELTY:** That Poisson count fluctuations are bounded on one side (because N ≥ 0) is standard probability. In the Everpresent-Λ literature, Ahmed et al. already discuss a Poisson formulation in which the Λ fluctuations can be positive semi-definite (gr-qc/0612128), which is the same kind of observation. I found no paper stating this exact inequality. That's unsurprising, since it's too trivial to publish. I'm calling it KNOWN in substance: a non-negative count gives a lower bound of −1 on the relative fluctuation.
- **Searches:** one query on "Sorkin fluctuating cosmological constant Poisson N ≥ 0 asymmetric bound / everpresent Lambda."
- **Verdict:** not worth keeping. It is trivial, it doesn't rest on the wild part, the cap is physically meaningless, and the English overclaims.

Sources:
- [Ahmed, Dodelson, Greene, Sorkin – Everpresent Λ (astro-ph/0209274)](https://arxiv.org/abs/astro-ph/0209274)
- [A Strong Constraint on Ever-Present Lambda (gr-qc/0612128)](https://arxiv.org/pdf/gr-qc/0612128)
- [Zwane, Afshordi, Sorkin – Everpresent Λ revisited (1703.06265)](https://ar5iv.arxiv.org/html/1703.06265)
- [Everpresent Lambda II: Structural Stability (1210.2589)](https://arxiv.org/pdf/1210.2589)
- [0710.1675](https://ar5iv.labs.arxiv.org/html/0710.1675)
