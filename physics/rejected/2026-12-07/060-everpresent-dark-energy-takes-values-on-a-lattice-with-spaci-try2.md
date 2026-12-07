# Everpresent dark energy takes values on a lattice with spacing within a factor 10 of ρ_M/√V, and its lowest value has probability exactly e^(−V)

- Hypothesis: #60 The cosmological constant fluctuates ([file](../../hypotheses/060-the-cosmological-constant-fluctuates.md), [Lean](../../formal/H060.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [060-everpresent-dark-energy-takes-values-on-a-lattice-with-spaci-try2.lean](060-everpresent-dark-energy-takes-values-on-a-lattice-with-spaci-try2.lean)

## Result

Fix any epoch k. Ignoring a probability-zero set of histories, the dark-energy density ρ_Λ(k) only takes values of the form b + c·n, where n = 0, 1, 2, ....

- **Every value is reachable.** Each value b + c·n has strictly positive probability.
- **The step size is tied to the ambient density.** The squared spacing obeys ρ_M(k)²/(100·V(k)) ≤ c² ≤ 100·ρ_M(k)²/V(k). So the spacing is within a factor 10 of ρ_M/√V. Under FRW scaling, ρ_M/√V is of order t⁻⁴ in Planck units.
- **The end value has an exact probability.** The end value b lies on the bounded side of the distribution. The probability that ρ_Λ(k) equals b is exactly e^(−V(k)).

So the hypothesis gives dark energy three properties that a smooth field would not have:

1. It is quantized, and the step size is set by the matter density and the causal 4-volume.
2. Its distribution has a hard edge on one side.
3. The chance of sitting exactly on that edge equals the Poisson chance that the whole causal past contains no spacetime atoms.

## How it follows from the hypothesis

1. Take the coupling α ≠ 0 from the Hypothesis and set b = −α and c = α/V(k). Then c ≠ 0, because α ≠ 0 and V(k) > 0.
2. **Spacing bounds.** Write c² = (α²/V)·(1/V). Part (2) of the Hypothesis puts α²/V within a factor 100 of ρ_M². Multiplying by 1/V > 0 gives both bounds on c².
3. **Lattice.** By part (1), almost surely ρ_Λ(k) = α(N−V)/V, where N = cnt k ω is a natural number. This equals −α + (α/V)·N, so the value lies on the progression with n = N (lemma `key`).
4. **Every value has positive probability.** For each n, take the set of histories with empty shells before k and exactly n atoms in shell k (`sN`).
   - On that set, N = n (`cnt_sN`).
   - The law gives the probability of this set as a product of Poisson masses. Every shell volume is positive because the pasts strictly grow (`dV_pos`), so every factor is positive (`cylW_pos`).
   - Up to a null set, this set lies inside {ρ_Λ(k) = b + c·n}, so that event has positive probability.
5. **The end value.** Almost surely, ρ_Λ(k) = −α holds exactly when α·N/V = 0. Since α ≠ 0, that means N = 0, which means every shell up to k is empty.
   - So {ρ_Λ = b} equals the set of histories with all shells up to k empty, up to a null set (`measure_congr`).
   - The law gives that set probability ∏ e^(−ΔV_i) = exp(−Σ ΔV_i) (`prod_poisL_zero`).
   - The shell volumes add up to V(k) (`sum_dV`), so the probability is e^(−V(k)).

## Why the hypothesis is needed

The world W0 has the same Poisson sprinkling, but its dark energy is identically 0.

- In W0, any value ρ_Λ takes with positive probability must be 0. If b and b + c both had positive probability, then 0 = b and 0 = b + c, so c = 0. That contradicts c ≠ 0.
- More generally, the lattice and the exact e^(−V) weight of its edge only appear when ρ_Λ is a nonzero multiple of the atom-count fluctuation, which is the wild claim. Part (2) of the Hypothesis is what ties the spacing to ρ_M/√V.

```lean
open MeasureTheory

/-- At every epoch the dark energy is, up to a null set, quantized on a one-sided arithmetic
progression `b + c n` (`n ∈ ℕ`). Every rung has positive probability, the squared spacing is
within a factor 100 of `rhoM ^ 2 / V`, and the end rung `b` has probability exactly
`exp (-V)`. -/
def Result (w : World) : Prop :=
  ∀ k : ℕ, ∃ b c : ℝ, c ≠ 0 ∧
    w.rhoM k ^ 2 / (100 * w.V k) ≤ c ^ 2 ∧ c ^ 2 ≤ 100 * w.rhoM k ^ 2 / w.V k ∧
    (∀ᵐ ω ∂w.P, ∃ n : ℕ, w.rhoL k ω = b + c * n) ∧
    (∀ n : ℕ, 0 < w.P {ω | w.rhoL k ω = b + c * n}) ∧
    w.P {ω | w.rhoL k ω = b} = ENNReal.ofReal (Real.exp (- w.V k))
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The Result's spacing bound, ρ_M²/(100V) ≤ c² ≤ 100ρ_M²/V, does match "spacing within a factor 10 of ρ_M/√V". But the headline says the dark energy's "lowest value has probability exactly e^(−V)", and the Result does not say that. The Result fixes only b, the end of a one-sided progression b + c·n, and c = α/V can have either sign. If α < 0, then b = −α is the highest value, not the lowest. The body text hedges with "bounded side", but the title overclaims. The text also adds a scaling of order t⁻⁴ and a comparison with "smooth fields" that are not in the Result. That is enough for NO.
- **FROM_WILD:** The Result is just part (1) of the Hypothesis, ρ_Λ = α(N−V)/V, rewritten as −α + (α/V)·N, plus Poisson facts about N that the World already assumes:
  - N is a natural number, which gives the lattice.
  - Every Poisson outcome has positive probability, which makes every rung reachable.
  - P(N=0) = e^(−V).

  Part (2) only rescales α² into the bound on c². Part (3), sign changes over time and the actual dynamical claim, is never used. Any nonzero affine function of a Poisson count gives the same "quantization", so nothing here rests on dark energy tracking the ambient density or changing sign. The result also has no physical content. A spacing of order ρ_M/√V ~ t⁻⁴ is about 10⁻²⁴⁰ in Planck units today, and e^(−V) with V ~ 10²⁴⁰ is effectively zero. Using the hypothesis like this is instantiation, not consequence.
- **NOVELTY:** In Sorkin's everpresent Λ, Λ ~ ΔN/V with N an integer Poisson count. The model in Ahmed–Dodelson–Greene–Sorkin (astro-ph/0209274) and later papers is built on exactly this, so the discreteness of Λ in steps of 1/V is built into it. The edge result P(N=0) = e^(−V) is textbook Poisson.
- **Searches:** "everpresent Lambda causal set Λ quantized discrete N Poisson fluctuation spacing 1/V Sorkin". Sources: https://arxiv.org/abs/astro-ph/0209274 ; https://arxiv.org/pdf/0710.1675 ; https://arxiv.org/pdf/gr-qc/0612128 ; https://arxiv.org/pdf/1903.11544 ; https://arxiv.org/pdf/2407.03395
- **Verdict:** Don't keep it. It is a trivial restatement of the ansatz, and the headline overclaims.
