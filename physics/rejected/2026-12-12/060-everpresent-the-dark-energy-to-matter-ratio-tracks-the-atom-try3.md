# Everpresent Λ: the dark-energy-to-matter ratio tracks the atom-count z-score within a factor 10, with one sign rule for all epochs

- Hypothesis: #60 The cosmological constant fluctuates ([file](../../hypotheses/060-the-cosmological-constant-fluctuates.md), [Lean](../../formal/H060.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [060-everpresent-the-dark-energy-to-matter-ratio-tracks-the-atom-try3.lean](060-everpresent-the-dark-energy-to-matter-ratio-tracks-the-atom-try3.lean)

## Result
Let N_k be the number of spacetime atoms in the causal past at epoch k, V_k its 4-volume, and z_k = (N_k − V_k)/√V_k the standardized Poisson excess of atoms (the z-score). Then there is one sign s = ±1 such that, almost surely, at every epoch:

1. **Fixed sign rule.** s·ρ_Λ·z_k ≥ 0. The sign of the dark energy follows the sign of the atom excess by one rule that holds for the whole cosmic history and for every history. If s = +1, extra atoms mean positive Λ and missing atoms mean negative Λ.
2. **Two-sided bound.** (1/10)·|z_k| ≤ |ρ_Λ|/ρ_M ≤ 10·|z_k|.

So within each history, the ratio of dark energy to matter at each epoch is an observable fact about that history: the number of atoms, in units of the Poisson noise, by which the causal past is over- or underpopulated. A universe where dark energy is about as large as matter (Ω_Λ/Ω_M of order 1) must have a causal past that is about one standard deviation off its mean atom count. A universe where dark energy is much smaller than matter must have a count that lands very close to V.

## How it follows from the hypothesis
1. Clause (1) gives, almost surely at each epoch, ρ_Λ = α·x/V with x = N − V. Write V = q·q with q = √V > 0.
2. Algebra gives α²/V = c², where c = |α|/q is the r.m.s. amplitude. It also gives |ρ_Λ| = c·|x/q| = c·|z|.
3. Clause (2) says ρ_M²/100 ≤ c² ≤ 100·ρ_M². Since c ≥ 0 and ρ_M > 0, taking square roots (argued by contradiction using a·a < b·b) gives ρ_M/10 ≤ c ≤ 10·ρ_M.
4. Multiplying step 3 by |z| ≥ 0 and using step 2 gives the two-sided bound.
5. Take s = sign(α), so that s·α = |α|. Then s·ρ_Λ·z = |α|·x²/q³ ≥ 0. This gives the fixed sign rule.
6. In Lean, these steps are combined almost surely through `filter_upwards` on clause (1).

## Why the hypothesis is needed
In the world W0, with the same Poisson sprinkling and FRW history but ρ_Λ ≡ 0, the lower bound would force z = 0 almost surely. But the cylinder event "no atoms in the first shell" has positive probability, and on that event N_0 = 0, so z_0 = −√V_0 ≠ 0. The result therefore fails in W0.

The result needs both parts of the hypothesis. Clause (1) ties ρ_Λ to the atom count history by history. Clause (2) fixes the coupling at the scale ρ_M√V. Without clause (2), the ratio |ρ_Λ|/ρ_M could be any fixed multiple of |z|.

```lean
open MeasureTheory

/-- Standardized Poisson excess (z-score) of atoms in the causal past at epoch `k`. -/
def zN (w : World) (k : ℕ) (ω : ℕ → ℕ) : ℝ :=
  ((cnt k ω : ℝ) - w.V k) / Real.sqrt (w.V k)

def Result (w : World) : Prop :=
  ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ k, ∀ᵐ ω ∂w.P,
    0 ≤ s * w.rhoL k ω * zN w k ω ∧
    |w.rhoL k ω| ≤ 10 * w.rhoM k * |zN w k ω| ∧
    w.rhoM k * |zN w k ω| ≤ 10 * |w.rhoL k ω|
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim says what Result says. The sign rule is 0 ≤ s·ρ_Λ·z. The two-sided bound is |ρ_Λ| ≤ 10ρ_M|z| together with ρ_M|z| ≤ 10|ρ_Λ|. The extra prose ("an observable fact about that history", "Ω_Λ/Ω_M of order 1 needs about a 1σ excess") is interpretation of the bound, not an additional claim. The W0 argument is also correct. On W0 the hypothesis is not merely unneeded but false, because clause (3) fails there. That shows the hypothesis is used. It does not show the result is deep.
- **From the wild part: no. The result is just the hypothesis rewritten.**
  - Clause (1) is ρ_Λ = α(N−V)/V. That equals (α/√V)·z, by the definition of z.
  - Clause (2) says α²/V lies in [ρ_M²/100, 100ρ_M²]. Taking square roots, |α|/√V lies in [ρ_M/10, 10ρ_M].
  - Multiplying the second line by |z| gives the two-sided bound, and taking s = sign(α) gives the sign rule. Together that is all of Result.
  - So Result is clauses (1) and (2) rearranged with a square root and a change of variables. It does not use clause (3), the sign-change claim, which is the only part with real probabilistic content.
  - The physics is weak too. "The ratio ρ_Λ/ρ_M tracks z within a factor 10" is just the defining ansatz of everpresent Λ, ρ_Λ ≈ ±ρ_M·z, which Clause (2) wrote in by hand. It is not a consequence, and the "coincidence is automatic" claim was put in by clause (2), not derived.
  - Nothing here follows from the wild idea beyond what was stipulated. The fixed sign rule only holds because α is one constant for all epochs.
- **Novelty: known.** The 1/√V Poisson-fluctuation scaling of Λ, and Λ tracking the ambient density at every epoch ("everpresent"), are the standard content of Sorkin's proposal (1987/1991) and of Ahmed–Dodelson–Greene–Sorkin. Search used: "everpresent Lambda causal set Λ proportional to (N-V)/V fluctuation 1/sqrt(V) Sorkin". I did not find the exact (N−V)/V form in the search results, but the scaling and the everpresence are standard.
- **Verdict: not worth keeping.** It is a tautological restatement of the hypothesis's own clauses.

Sources:
- [Everpresent Lambda (astro-ph/0209274)](https://arxiv.org/abs/astro-ph/0209274)
- [arXiv 0710.1675](https://www.arxiv.org/pdf/0710.1675)
- [The causal set approach to quantum gravity (1903.11544)](https://arxiv.org/pdf/1903.11544)
- [A Strong Constraint on Ever-Present Lambda (gr-qc/0612128)](https://arxiv.org/pdf/gr-qc/0612128)
- [arXiv 2304.03819](https://arxiv.org/html/2304.03819v2)
- [Out of Nowhere (2009.02951)](https://arxiv.org/pdf/2009.02951)
- [ar5iv 1703.06265](https://ar5iv.arxiv.org/html/1703.06265)
