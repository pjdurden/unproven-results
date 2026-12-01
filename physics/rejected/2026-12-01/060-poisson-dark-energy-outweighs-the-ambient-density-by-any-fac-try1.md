# Poisson dark energy outweighs the ambient density by any factor with positive probability

- Hypothesis: #60 The cosmological constant fluctuates ([file](../../hypotheses/060-the-cosmological-constant-fluctuates.md), [Lean](../../formal/H060.lean))
- Date: 2026-12-01
- Status: REJECTED
- Lean: [060-poisson-dark-energy-outweighs-the-ambient-density-by-any-fac-try1.lean](060-poisson-dark-energy-outweighs-the-ambient-density-by-any-fac-try1.lean)

## Result
Take any epoch `k` and any factor `M`. With positive probability, the dark-energy density at epoch `k` is larger in absolute value than `M` times the ambient density at that epoch:

`0 < P{ ω : M · ρ_M(k) < |ρ_Λ(k, ω)| }`.

The hypothesis keeps the r.m.s. size of the dark energy within a factor of 10 of the matter density. Even so, no multiple of the matter density bounds the size of the dark energy. At every cosmic epoch, histories where dark energy outweighs matter by a factor of a million, or by any other factor, have nonzero probability. So the fluctuation picture never rules out an extremely dark-energy-dominated universe at any epoch. It only makes one unlikely.

## How it follows from the hypothesis
1. The hypothesis supplies a coupling `α ≠ 0` and the almost-sure identity `ρ_Λ(k) = α (N_k − V_k)/V_k`, where `N_k` is the number of atoms in the causal past.
2. By the Archimedean property, pick a natural number `n > V_k + |M| ρ_M(k) V_k / |α|`.
3. Take the "spike" configuration: no atoms in shells `0, …, k−1` and `n` atoms in shell `k`. Every history in this cylinder set has exactly `N_k = n` (lemma `spike_cnt`).
4. The pasts strictly grow, so every shell volume `dV_i` is positive (lemma `dVw_pos`). So every Poisson weight `e^{−r} r^s/s!` is positive, and by the sprinkling law the cylinder has positive probability.
5. The rest is algebra (lemma `big_ratio`). If `x > V + |M| r V/|α|`, then `|α (x − V)/V| ≥ |α|(x − V)/V > |M| r ≥ M r`.
6. Each history in the cylinder either satisfies the identity from step 1 or lies in the exceptional set. If it satisfies the identity, steps 3 and 5 put it in the target event. The exceptional set has probability zero. So `0 < P(cylinder) ≤ P(target) + 0`.

## Why the hypothesis is needed
The world `W0` keeps the same geometry, sprinkling law and FRW scaling, but its dark energy is identically zero. There the event `0 · ρ_M(0) < |ρ_Λ(0)|` is empty, so the Result fails. The Result holds only because a nonzero coupling ties the dark energy to the Poisson count of spacetime atoms, and that count is unbounded.

```lean
/-- Shell configuration: `n` atoms in shell `k`, none elsewhere. -/
def spike (k n : ℕ) (i : ℕ) : ℕ := if i = k then n else 0

/-- At every epoch, dark energy exceeds any fixed multiple of the ambient density
with positive probability. -/
def Result (w : World) : Prop :=
  ∀ (k : ℕ) (M : ℝ), 0 < w.P {ω | M * w.rhoM k < |w.rhoL k ω|}
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH.** The main statement, "for every k and M, 0 < P{M·ρ_M(k) < |ρ_Λ(k)|}", matches Result. But the English adds two things Result does not support:

- **"Only makes one unlikely."** Result gives a lower bound on probability (it is positive). It says nothing about the event being unlikely. That is an extra claim.
- **"Dark energy outweighs matter."** Result uses |ρ_Λ|. So the event includes very negative ρ_Λ, which is not "dark-energy-dominated" in the usual sense.

Since I'm unsure, the rule says answer NO.

**FROM_WILD.** The proof uses only clause (1) with α ≠ 0. It needs ρ_Λ = α(N−V)/V almost surely, and that N is Poisson with V > 0. Clauses (2) and (3) are never used: the factor-10 comparability and the sign changes. Clause (2) is what ties the idea to Sorkin, so the physics content goes unused. What remains is a textbook fact: a Poisson variable has unbounded support with positive mass at every n, so any nonzero affine function of it exceeds any bound with positive probability. The W0 counterexample only shows that α ≠ 0 is needed. That is a trivial use of the hypothesis, not a use of the wild part.

The statement is also physically empty. In the real model V ~ 10^240 in Planck units. The tail probabilities in play are like e^{−V}, which no observation can reach. The claim "never ruled out at any epoch" says nothing about the physics. The literature asks a sharper question, how often Λ dominates. Barrow (gr-qc/0612128) argues that in the simple Poisson model Λ is effectively never dominant for 0 ≤ z < 1000. That is a much stronger and more relevant statement.

**NOVELTY.** That the Poisson pmf is positive on every n is elementary. Within everpresent Λ, the fact that ρ_Λ is a random variable with Gaussian/Poisson tails about its r.m.s. H² size is built into the model from the start (Ahmed–Dodelson–Greene–Sorkin; Zwane–Afshordi–Sorkin). I found no paper that states this exact "any multiple with positive probability" claim, but it adds nothing.

**Verdict:** not worth keeping.

Sources:
- [Barrow, A Strong Constraint on Ever-Present Lambda (gr-qc/0612128)](https://arxiv.org/pdf/gr-qc/0612128)
- [Everpresent Lambda II: Structural Stability (1210.2589)](https://arxiv.org/pdf/1210.2589)
- [Sorkin, 0710.1675](https://www.arxiv.org/pdf/0710.1675)
- [Das, Nasiri, Yazdi 2023 (2304.03819)](https://arxiv.org/html/2304.03819v2)
- [Causal set review (1903.11544)](https://arxiv.org/pdf/1903.11544)
- [1703.06265](https://ar5iv.arxiv.org/html/1703.06265)
