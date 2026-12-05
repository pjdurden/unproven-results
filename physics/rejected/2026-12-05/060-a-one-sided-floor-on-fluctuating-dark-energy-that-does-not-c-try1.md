# A one-sided floor on fluctuating dark energy that does not change over cosmic time

- Hypothesis: #60 The cosmological constant fluctuates ([file](../../hypotheses/060-the-cosmological-constant-fluctuates.md), [Lean](../../formal/H060.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [060-a-one-sided-floor-on-fluctuating-dark-energy-that-does-not-c-try1.lean](060-a-one-sided-floor-on-fluctuating-dark-energy-that-does-not-c-try1.lean)

## Result

In any world where the hypothesis holds, there is a sign σ ∈ {+1, −1} and a single constant c such that:

1. **Fixed floor.** Almost surely, at every epoch k, σ·ρΛ(k) ≥ −c. One side of the dark energy is bounded by one number for all of cosmic history and in every history.
2. **Comparable to the ambient density.** At every epoch, c² ≤ 100·ρM(k)²·V(k). The floor is at most 10·ρM·√V, where V is the 4-volume of the causal past.

The dark energy changes sign and its typical size follows the ambient density. Even so, it cannot fluctuate symmetrically. The bound comes from the fact that the causal past can never contain fewer than zero atoms. So the deficit side, or the excess side if the coupling is negative, has a fixed floor. The other side has no such bound.

## How it follows from the hypothesis

1. Take the coupling α ≠ 0 from the hypothesis. Then α < 0 or α > 0.
2. Part (2) of the hypothesis gives α²/V(k) ≤ 100·ρM(k)². Multiplying by V(k) > 0 gives α² ≤ 100·ρM(k)²·V(k). Set c = |α|, which is α or −α, so c² = α².
3. By part (1), almost surely ρΛ(k) = α·x with x = (N − V)/V. Here N = cnt k ω, the number of atoms in the causal past.
4. N is a natural number, so N ≥ 0. Since V > 0, this gives x ≥ −1, that is x + 1 ≥ 0.
5. If α > 0, take σ = 1. Then ρΛ + α = α(x + 1) ≥ 0, so ρΛ ≥ −α. If α < 0, take σ = −1. Then α(x + 1) ≤ 0, so −ρΛ ≥ α = −c. In both cases the bound holds almost surely, for every k, with the same c.

## Why the hypothesis is needed

Take the same FRW history and the same Poisson sprinkling, but set the dark energy to ρΛ(k) = N(k) − V(k). This is the raw atom-count fluctuation without the 1/V scaling.

- At epoch 0: V = 16 and ρM = 1/4, so 100·ρM²·V = 100. Any admissible c therefore satisfies c ≤ 10.
- The histories with no atoms in the first shell have positive probability, and there ρΛ(0) = −16 < −10. This rules out σ = 1.
- The histories with 100 atoms in the first shell also have positive probability, and there ρΛ(0) = 84 > 10. This rules out σ = −1.

So in this world the result fails. Proportionality to (N − V)/V with a fixed coupling is exactly what produces the floor.

```lean
/-- The dark energy has a one-sided floor `-c`, constant over all of cosmic history
(after choosing the sign `σ`), and the floor is at most `10 ρM √V` at every epoch. -/
def Result (w : World) : Prop :=
  ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ c : ℝ, ∀ k,
    c ^ 2 ≤ 100 * w.rhoM k ^ 2 * w.V k ∧ ∀ᵐ ω ∂w.P, -c ≤ σ * w.rhoL k ω
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH.** The numbered claims in the English summary match the Lean `Result`: there is a sign σ and a single constant c, almost surely σ·ρΛ(k) ≥ −c, and c² ≤ 100·ρM(k)²·V(k). But point 2 is headed "Comparable to the ambient density", and the bound does not say that. The bound gives c ≤ 10·ρM·√V, which is √V times larger than ρM. In Planck units V is huge (about 10^240 today), so this is not "comparable" in any physical sense. In the FRW model ρM·√V is roughly constant (t⁻²·t²), so the condition only says c is at most some fixed O(1) Planck-scale number. The summary also says the dark energy "cannot fluctuate symmetrically", which oversells the result. The floor sits at −|α|, but the typical size is |α|/√V, so the floor is about √V standard deviations away. The Poisson count is already essentially symmetric at that scale. The summary also never says the floor is physically empty. The heading and framing promise more than the statement gives, so I answer NO.
- **FROM_WILD.** The proof uses nothing wild. It needs only that N is a natural number (N ≥ 0) and V > 0, which gives (N−V)/V ≥ −1. From that, ρΛ = α·x ≥ −|α|. The size bound is part (2) of the hypothesis multiplied through by V. The sign-change part (3), which is the distinctive claim, is never used. Writing ρΛ as a fixed multiple of an affine function of a count that is bounded below is a modelling assumption. A lower bound on it follows from N ≥ 0 by definition. The counterexample shows only that removing the 1/V normalisation breaks the bound, which is about the modelling choice, not the physics. The hypothesis is used trivially.
- **NOVELTY.** I ran one search on Sorkin's "everpresent Λ" literature (Ahmed–Dodelson–Greene–Sorkin; "Everpresent Lambda II"; reviews). None of the results explicitly states this floor, but it is an immediate consequence of the setup and adds no physics: a floor √V standard deviations away is unobservable. It is not worth keeping.

Sources:
- [Ahmed, Dodelson, Greene, Sorkin, astro-ph/0209274](https://arxiv.org/pdf/astro-ph/0209274v1.pdf)
- [Sorkin, 0710.1675](https://www.arxiv.org/pdf/0710.1675)
- [Everpresent Lambda II, 1210.2589](https://arxiv.org/pdf/1210.2589)
- [On cosmological constant in Causal Set theory, 0706.0041](https://arxiv.org/pdf/0706.0041)
- [Sorkin, hep-th/9911102](https://arxiv.org/pdf/hep-th/9911102)
- [Causal set review, 1903.11544](https://arxiv.org/pdf/1903.11544)
