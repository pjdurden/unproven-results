# Everpresent Λ has one hard floor that never changes over cosmic time, and no ceiling

- Hypothesis: #60 The cosmological constant fluctuates ([file](../../hypotheses/060-the-cosmological-constant-fluctuates.md), [Lean](../../formal/H060.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [060-everpresent-has-one-hard-floor-that-never-changes-over-cosmi-try3.lean](060-everpresent-has-one-hard-floor-that-never-changes-over-cosmi-try3.lean)

## Result
In any world that satisfies the hypothesis, the dark energy is lopsided. There is a sign σ = ±1 and one number L > 0 that is the same at every epoch, such that:

1. **Hard floor.** At every epoch, σ·ρ_Λ ≥ −L almost surely. In one direction the dark energy never goes past a fixed amount, at any time in cosmic history.
2. **The floor is reached.** At every epoch, σ·ρ_Λ = −L exactly with positive probability.
3. **The ambient density bounds the floor.** At every epoch, L ≤ 10·ρ_M·√V.
4. **No ceiling.** At every epoch and for every M, σ·ρ_Λ > M with positive probability.

The fluctuation is unbounded in one direction and capped in the other. The cap stays fixed as the universe expands, even though ρ_M decays.

## How it follows from the hypothesis
1. Pick σ = sign(α), so that σ·α = |α|. Set L = |α|, which is positive because α ≠ 0.
2. Clause (1) says that almost surely σ·ρ_Λ = |α|·(N − V)/V, where N = cnt k ω is a natural number. Because N ≥ 0, (N − V)/V ≥ −1. So σ·ρ_Λ ≥ −|α| almost surely, and this floor is the same at every epoch.
3. Clause (2) gives α² ≤ 100·ρ_M²·V = (10·ρ_M·√V)². Both sides are nonnegative, so |α| ≤ 10·ρ_M·√V.
4. V increases, so every shell volume is positive. Under `law`, every cylinder event that fixes the shell counts up to epoch k therefore has positive probability.
5. **Floor reached.** On the cylinder where every shell up to epoch k is empty, N = 0. With clause (1), σ·ρ_Λ = −|α| almost everywhere on a set of positive measure.
6. **No ceiling.** Given M, choose a natural number N > V·(1 + |M|/|α|). On the cylinder where shell k holds N atoms and the earlier shells are empty, cnt = N. Then |α|·(N − V)/V > |M| ≥ M. This holds almost everywhere on a set of positive measure.
7. Steps 5 and 6 use a small lemma: if a set A has positive measure and almost every point of A lies in T, then T has positive measure.

## Why the hypothesis is needed
The result needs two things together. First, the dark energy must be tied to a nonnegative atom count through a nonzero coupling; the count being nonnegative is what gives the floor. Second, the sprinkling must be Poisson, so that every finite configuration has positive probability; that makes the floor reachable and leaves the other side unbounded.

The World `W0` satisfies every axiom of `World`, including the same Poisson sprinkling, but sets ρ_Λ ≡ 0. There the set {0 < σ·ρ_Λ} is empty, so the "no ceiling" part fails. That is what `needs` proves.

```lean
open MeasureTheory

/-- Everpresent Λ is lopsided: for one sign `σ`, the dark energy `σ ρ_Λ` has a hard floor
`-L` that is the same at every epoch, is reached with positive probability, is bounded by
`10 ρ_M √V`, and has no ceiling: it exceeds every level with positive probability. -/
def Result (w : World) : Prop :=
  ∃ σ L : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < L ∧ ∀ k : ℕ,
    L ≤ 10 * w.rhoM k * Real.sqrt (w.V k) ∧
    (∀ᵐ ω ∂w.P, -L ≤ σ * w.rhoL k ω) ∧
    0 < w.P {ω | σ * w.rhoL k ω = -L} ∧
    ∀ M : ℝ, 0 < w.P {ω | M < σ * w.rhoL k ω}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**Match.** The English matches the Lean `Result`. σ = ±1. L > 0 is one number fixed before ∀k, so it is the same at every epoch. Then: L ≤ 10·ρ_M·√V, an almost-sure floor σρ_Λ ≥ −L, positive probability that σρ_Λ = −L exactly, and positive probability of exceeding any M. Two small points, neither of which counts against the match. The "How it follows" section refers to a `needs` theorem that isn't in the Lean shown; `notAlways` only shows the Hypothesis can fail, not that the Result does. And "even though ρ_M decays" is commentary. Under `scaling`, ρ_M·√V ~ t⁻²·t² = O(1), so a fixed L under that bound is automatic, not surprising.

**From the wild part: no.** All the hypothesis contributes is clause (1): ρ_Λ = α·(N−V)/V almost surely, with N ~ Poisson(V). After that the Result is a standard fact about any nonzero affine image of a Poisson variable. N ≥ 0 gives the floor −|α|. P(N=0) = e^{−V} > 0 means the floor is reached. The unbounded Poisson tail means there is no ceiling. Clause (2) only gives the trivial bound on L, since α² ≤ 100ρ_M²V. Clause (3), the sign change and the "wild" dynamical content, is never used. The proof is a lemma about the Poisson distribution with a physics label substituted in.

**The physics is also empty.** The floor is reached only when the observer's causal past contains zero elements, an event of probability e^{−V} with V ~ 10²⁴⁰ in Planck units. The floor value is |α| ~ ρ_M√V = O(1) in Planck units, a Planck-scale density about 10¹²⁰ times the observed Λ. That is far outside any regime the model or the data can reach. Saying the floor "never changes over cosmic time" just restates that α is constant by assumption. The Lean model also builds the result in. Real Everpresent-Λ realizations (Ahmed–Dodelson–Greene–Sorkin, Zwane–Afshordi–Sorkin) evolve Λ through a stochastic ODE driven by the fluctuation, not ρ_Λ = α·(N−V)/V exactly. So the floor here is an artifact of the formalization, not a prediction of the model.

**Novelty.** The fact that a Poisson count is skewed, with a hard zero and an unbounded tail, is textbook. The literature discusses the sign structure of everpresent Λ directly: Barrow, gr-qc/0612128, argues the Λ fluctuations are symmetric and negative about half the time, and suggests a positive semi-definite variant. I found no paper stating this exact "Planck-scale floor" result, but only because it is trivial and physically vacuous, not because it is new.

**Verdict:** don't keep it.

Searches: "everpresent Lambda causal set Poisson fluctuation asymmetric lower bound negative cosmological constant".

Sources:
- [Everpresent Lambda (astro-ph/0209274)](https://arxiv.org/abs/astro-ph/0209274)
- [A Strong Constraint on Ever-Present Lambda (gr-qc/0612128)](https://arxiv.org/abs/gr-qc/0612128)
- [Cosmological Tests of Everpresent Λ (1703.06265)](https://arxiv.org/pdf/1703.06265)
