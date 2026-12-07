# Fluctuating Λ makes matter track V^(-1/2) to within a factor 10^4 and caps one side of the dark energy

- Hypothesis: #60 The cosmological constant fluctuates ([file](../../hypotheses/060-the-cosmological-constant-fluctuates.md), [Lean](../../formal/H060.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [060-fluctuating-makes-matter-track-v-1-2-to-within-a-factor-10-4-try1.lean](060-fluctuating-makes-matter-track-v-1-2-to-within-a-factor-10-4-try1.lean)

## Result
Take any world that satisfies the hypothesis. Two things then hold.

1. **Matter must follow the causal-set law.** The ambient density follows ρ_M ∝ V^(-1/2) at every epoch, within a universal factor. For all epochs j and k:
   ρ_M(k)² V(k) ≤ 10⁴ · ρ_M(j)² V(j).
   This is a constraint on the deterministic cosmic history alone. Standard FRW scaling only bounds ρ_M² V between a³ and A³, where a and A are the World's own scaling constants. The spread A/a can be as large as you like. The hypothesis fixes the spread at 10⁴ whatever the world.

2. **One side of the dark energy is capped.** There is an orientation s = ±1 such that, almost surely and at every epoch, a dark-energy value of the "wrong" sign (s·ρ_Λ < 0) obeys
   (s·ρ_Λ)² ≤ 100 · ρ_M² V.
   Fluctuations in the other direction have no such bound. The reason is that a causal past cannot hold a negative number of atoms.

## How it follows from the hypothesis
1. Multiply the lower half of the comparability clause, ρ_M²/100 ≤ α²/V, by V > 0. This gives ρ_M(k)² V(k) ≤ 100 α² (`rho_le`).
2. Multiply the upper half, α²/V ≤ 100 ρ_M², by V. This gives α² ≤ 100 ρ_M(j)² V(j) (`alpha_le`).
3. The coupling α is the same at every epoch. Chaining steps 1 and 2 through α² gives part 1.
4. The count N = cnt k ω is a natural number, so the relative fluctuation x = (N − V)/V is at least −1 (`ratio_ge`).
5. Since α ≠ 0, choose s = sign(α), so that s·α > 0. Almost surely ρ_Λ = α·x, so s·ρ_Λ = (sα)·x. If s·ρ_Λ < 0, then x < 0. Together with x ≥ −1 this gives x² ≤ 1. So (s·ρ_Λ)² = α² x² ≤ α² (`floor_aux`).
6. By step 2, α² ≤ 100 ρ_M² V. The bound holds on the full-measure set where clause (1) holds, which gives part 2.

## Why the hypothesis is needed
Consider the world W2. It uses the same times, volumes and Poisson sprinkling as the literature model. Its ambient density is 1000 × (the standard t⁻²) at epoch 0 and the standard t⁻² afterwards. W2 meets every World axiom, with scaling constants a = 1 and A = 1000. But ρ_M(0)² V(0) = 10⁶, while ρ_M(1)² V(1) = 1. That breaks the 10⁴ tracking bound.

```lean
open MeasureTheory

/-- (1) The ambient density tracks `V^(-1/2)` within a universal factor `10^4` across all
epochs. (2) For one orientation `s = ±1`, almost surely at every epoch a dark-energy value
of the wrong sign obeys `(s ρΛ)^2 ≤ 100 ρM^2 V`. -/
def Result (w : World) : Prop :=
  (∀ j k, w.rhoM k ^ 2 * w.V k ≤ 10000 * (w.rhoM j ^ 2 * w.V j)) ∧
  ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ k, ∀ᵐ ω ∂w.P,
    s * w.rhoL k ω < 0 → (s * w.rhoL k ω) ^ 2 ≤ 100 * (w.rhoM k ^ 2 * w.V k)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English states both parts of Result correctly. Part 1 is ρ_M(k)²V(k) ≤ 10⁴·ρ_M(j)²V(j) for all j and k. Part 2 is the one-sided cap (sρ_Λ)² ≤ 100ρ_M²V for the wrong-sign values, almost surely, for one s = ±1. The comparison with plain FRW scaling is also right: the scaling axiom alone only bounds ρ_M²V between a³ and A³. The W2 counterexample is extra commentary and does not add to the claim.
- **FROM_WILD (no).** Neither part depends on the wild idea that dark energy is Poisson noise of spacetime atoms.
  - Part 1 comes only from clause (2), "|α|/√V lies within a factor 10 of ρ_M with one fixed α". Squaring gives ρ_M²V ∈ [α²/100, 100α²] at every epoch, and chaining two epochs through α² gives the 10⁴. This is a restatement of the comparability clause, made a little stronger by the modelling choice that α is a single fixed number. It does not use the Poisson law or the random dark energy at all. The headline "matter tracks V^(-1/2)" is just Sorkin's Λ ~ V^(-1/2) ~ ρ_crit relation read in reverse.
  - Part 2 follows from N ∈ ℕ, so (N−V)/V ≥ −1, plus the same α² bound. That a count cannot go below zero is a trivial fact about the definition, not physics. The Poisson law, the sign-change clause (3), and everything else stochastic are never used.
- **NOVELTY (known).** The relation ρ_Λ ~ V^(-1/2) ~ H² ~ ρ_M is the founding statement of Everpresent Λ. It goes back to Sorkin's 1987 heuristic and is central to Ahmed–Dodelson–Greene–Sorkin, the Zwane–Afshordi–Sorkin fits, and the Das–Nasiri–Yazdi review. The negative-side bound ρ_Λ ≥ −|α|/V⁰ (i.e. x ≥ −1) is an immediate consequence of the definition and has no physical content. Search: "Sorkin cosmological constant fluctuation Λ ~ 1/√V causal set everpresent Λ ambient density".
- **Verdict:** not worth keeping. It is algebra on the hypothesis's own comparability clause plus the fact that a count cannot be negative.

Sources:
- [Ahmed, Dodelson, Greene, Sorkin ,  Everpresent Λ (astro-ph/0209274)](https://arxiv.org/abs/astro-ph/0209274)
- [Das, Nasiri, Yazdi ,  Aspects of Everpresent Λ (I) (2304.03819)](https://arxiv.org/html/2304.03819v2)
- [Zwane, Afshordi, Sorkin (1703.06265)](https://arxiv.org/abs/1703.06265)
- [arXiv 0710.1675](https://arxiv.org/abs/0710.1675)
- [Out of Nowhere: emergence of spacetime from causal sets (2009.02951)](https://arxiv.org/pdf/2009.02951)
