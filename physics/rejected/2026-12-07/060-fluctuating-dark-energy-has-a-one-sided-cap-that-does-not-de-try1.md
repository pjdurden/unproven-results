# Fluctuating dark energy has a one-sided cap that does not depend on the epoch

- Hypothesis: #60 The cosmological constant fluctuates ([file](../../hypotheses/060-the-cosmological-constant-fluctuates.md), [Lean](../../formal/H060.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [060-fluctuating-dark-energy-has-a-one-sided-cap-that-does-not-de-try1.lean](060-fluctuating-dark-energy-has-a-one-sided-cap-that-does-not-de-try1.lean)

## Result
Under the fluctuating-Λ hypothesis there is a fixed sign σ (+1 or −1) with the following property. Take any epoch k and any reference epoch j. Almost surely, if the dark energy at epoch k has sign −σ, then its size is at most 10 · rhoM(j) · √V(j). In the Lean statement this is ρ_Λ(k)² ≤ 100 · rhoM(j)² · V(j).

So excursions of one sign are capped, and the cap does not change with cosmic time: the same bound holds for every reference epoch j at once. Excursions of the other sign have no such cap. Part (3) of the hypothesis guarantees that both signs actually occur, so the capped side is not empty. With FRW scaling, rhoM²V stays of order one in Planck units. The cap is therefore a fixed Planck-scale number, even though the ambient density keeps falling.

## How it follows from the hypothesis
1. Let x = (N − V)/V be the relative Poisson fluctuation. The count N of atoms in the causal past can never be negative, so x ≥ −1 for every history and every epoch (`hx`).
2. Part (2) at an arbitrary epoch j says α²/V(j) ≤ 100 · rhoM(j)². Multiplying by V(j) > 0 gives α² ≤ 100 · rhoM(j)² · V(j) (`hb`). The coupling α is the same at every epoch, so this one inequality applies to all of them.
3. Take σ to be the sign of α, so σα > 0. By part (1), almost surely ρ_Λ(k) = αx. If σ · ρ_Λ(k) < 0, then (σα) · x < 0, which forces x < 0 (`key`, first step).
4. Combining this with step 1 gives −1 ≤ x < 0, so x² ≤ 1. Then ρ_Λ(k)² = α²x² ≤ α² ≤ 100 · rhoM(j)² · V(j) (`key`).
5. The `filter_upwards` step carries the almost-sure equation from part (1) through steps 3 and 4. Splitting on the sign of α supplies σ = ±1 (`main`).

## Why the hypothesis is needed
Without the hypothesis nothing ties the dark energy to a count that is bounded below. Take the same FRW history and Poisson sprinkling, but let the dark energy be the deterministic sequence −11, 11, 11, … (the world `W2`). In that world rhoM(0)² · V(0) = 1, so the cap at reference epoch 0 is 100. Each choice of σ has an epoch where the dark energy has the uncapped sign and its square is 121 > 100: epoch 0 for σ = +1, epoch 1 for σ = −1. The bad event is the whole sample space, and that space has positive probability under the sprinkling law, so the almost-sure statement fails (`needs`).

```lean
open MeasureTheory

def Result (w : World) : Prop :=
  ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ k j : ℕ, ∀ᵐ ω ∂w.P,
    s * w.rhoL k ω < 0 → w.rhoL k ω ^ 2 ≤ 100 * w.rhoM j ^ 2 * w.V j
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH.** In Lean, `s * rhoL k ω < 0` means the dark energy has the sign opposite to s. The bound `rhoL² ≤ 100·rhoM(j)²·V(j)` holds for every k and j. That matches the English. Some English sentences go beyond Result, but they are commentary and true from the World/Hypothesis assumptions. "Part (3) makes the capped side non-empty" comes from the hypothesis, not from Result. "rhoM²V is order one" comes from the `scaling` field (t⁻⁴·t⁴). They don't make the claim wrong, but they aren't part of Result.
- **FROM_WILD: NO.** Result is just N ≥ 0, so x = (N−V)/V ≥ −1. Add the fixed coupling α and you get |ρ_Λ| ≤ |α| on the side where x < 0. Part (2) then just restates |α| as ≤ 10·rhoM(j)·√V(j). The "wild" claim, that dark energy is spacetime-atom Poisson noise, is used only to write ρ_Λ = αx. After that the proof is "a nonnegative count can't fall below zero". It's a trivial bound on any linear function of a nonnegative count, not physics.
- **The cap is physically empty.** With FRW scaling, rhoM²V ~ O(1) in Planck units. So the cap says |ρ_Λ| on one side stays below about the Planck density. That is about 10¹²⁰ times larger than the r.m.s. fluctuation |α|/√V that the hypothesis is about. The cap only bites when the fluctuation reaches about √V standard deviations. That is the trivial "can't have fewer than zero atoms" edge, so the cap can't be tested and doesn't constrain everpresent Λ.
- **The W2 counterexample** only shows that a free, arbitrary ρ_Λ isn't bounded. It doesn't show that the content depends on the wild physics.
- **Novelty.** I ran one search and found no paper stating this one-sided bound. That's unsurprising, because it's too trivial to publish. The literature does discuss constraints on α (Barrow, α ≲ 0.02) and a slight excess of positive over negative values. Neither is this result.
- **Verdict:** not worth keeping.

Sources:
- [Ahmed, Dodelson, Greene, Sorkin, "Everpresent Lambda" (astro-ph/0209274)](https://www.arxiv.org/abs/astro-ph/0209274)
- [Barrow, "A Strong Constraint on Ever-Present Lambda" (gr-qc/0612128)](https://arxiv.org/pdf/gr-qc/0612128)
- [Das, Nasiri, Yazdi, "Aspects of Everpresent Λ (I)" (2304.03819)](https://arxiv.org/abs/2304.03819v2)
- [Everpresent Lambda II: Structural Stability (1210.2589)](https://arxiv.org/pdf/1210.2589)
