# The dark-energy to matter ratio exceeds any bound with positive probability

- Hypothesis: #60 The cosmological constant fluctuates ([file](../../hypotheses/060-the-cosmological-constant-fluctuates.md), [Lean](../../formal/H060.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [060-the-dark-energy-to-matter-ratio-exceeds-any-bound-with-posit-try1.lean](060-the-dark-energy-to-matter-ratio-exceeds-any-bound-with-posit-try1.lean)

## Result
Take any epoch `k` and any constant `C`. The set of histories where `|ρ_Λ(k)| > C · ρ_M(k)` has positive probability. The hypothesis makes dark energy comparable to the ambient density only in r.m.s. size, not pointwise. At every epoch, dark energy can outweigh matter by any factor you name, with nonzero probability. So the hypothesis rules out every deterministic bound of the form `|ρ_Λ| ≤ C ρ_M`.

## How it follows from the hypothesis
1. Every shell volume `dV V i` is positive, because `V 0 > 0` and `V` is strictly increasing (`dVw_pos`).
2. By the `law` field, every finite cylinder of shell counts has strictly positive probability. Its probability is `ofReal` of a product of positive Poisson weights (`cylw_pos`).
3. Fix `k` and `C`. Choose a natural number `n > V_k + (|C| ρ_M / |α|) V_k`. Take the cylinder where shells `0..k-1` are empty and shell `k` holds `n` atoms. On this cylinder, `cnt k ω = n` (`cnt_of_zero`).
4. Part (1) of the hypothesis gives `ρ_Λ(k) = α (N - V)/V` outside a null set `bad`. On the cylinder this yields `|ρ_Λ| = |α| (n - V)/V > |C| ρ_M ≥ C ρ_M`. This real inequality needs `α ≠ 0` (`ratio_key`).
5. So the cylinder lies inside `target ∪ bad`. Since `P(bad) = 0`, we get `0 < P(cylinder) ≤ P(target) + 0`.

## Why the hypothesis is needed
The world `W0` has the same kinematics and the same Poisson law, but `ρ_Λ ≡ 0`. There the set `{0 · ρ_M < |ρ_Λ|}` is empty, so the Result fails (`needs`). The Result holds because the hypothesis makes dark energy a nonzero multiple of the Poisson fluctuation in the atom count. A nonzero coupling ties `ρ_Λ` to the atom count `N`, and `N` is unbounded.

```lean
/-- At every epoch, and for every factor `C`, the dark energy exceeds `C` times the
ambient density in absolute value with positive probability. -/
def Result (w : World) : Prop :=
  ∀ k : ℕ, ∀ C : ℝ, 0 < w.P {ω | C * w.rhoM k < |w.rhoL k ω|}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches `Result`: for every epoch k and every real C, the event |ρ_Λ(k)| > C·ρ_M(k) has positive probability. "Rules out every deterministic bound |ρ_Λ| ≤ Cρ_M" is a direct restatement of this, not an extra claim.
- **The proof uses only a small piece of the hypothesis.** It uses clause (1), ρ_Λ = α(N−V)/V almost surely, and α ≠ 0. It never uses clause (2), the factor-of-10 r.m.s. comparability, or clause (3), the sign changes. Those are the parts that carry the physics claim ("always comparable to the ambient density").
- **What remains is textbook probability.** Any nonzero multiple of an affine function of a Poisson count is unbounded in absolute value. Every outcome of a Poisson variable has positive probability. Together these give the Result. The cylinder construction in the proof is just a way of saying "Poisson has full support on ℕ." Nothing in it is specific to causal sets or dark energy.
- **The sigma-algebra and `law` field are also generic.** The positivity of every cylinder comes from the modelling assumption that P is a Poisson sprinkling, not from the wild idea.
- **Physically empty.** It is obvious, and the authors themselves say it, that a fluctuating Λ has tails that can outweigh matter by any factor. "Comparable" in ADGS is explicitly an r.m.s. statement. A finer point: in the real model, Λ follows a recursive or stochastic ansatz, not a pointwise Poisson ratio, so even the instantiation is idealized.
- **Novelty.** The fact that Ω_Λ fluctuates widely and occasionally takes large values is a central feature studied in the original paper and its follow-ups. For example, the 2012 Everpresent Λ II paper reports that the observed Ω_Λ comes out in about 2% of simulations for α ≈ 1/30, and that larger α gives larger fluctuations. The 2023 Everpresent Λ (I) paper shows the same widening with α. The tail statement itself is standard Poisson math.
- **Search used:** "Ahmed Dodelson Greene Sorkin everpresent Lambda fluctuations Omega_Lambda large values probability".
- **Verdict:** not worth keeping. It is a trivial corollary of Poisson unbounded support, and the wild content of the hypothesis is decorative.

Sources:
- [Everpresent Λ, astro-ph/0209274](https://www.arxiv.org/abs/astro-ph/0209274)
- [Everpresent Lambda II: Structural Stability, 1210.2589](https://arxiv.org/pdf/1210.2589)
- [Aspects of Everpresent Λ (I), 2304.03819](https://arxiv.org/pdf/2304.03819)
- [A Strong Constraint on Ever-Present Lambda, gr-qc/0612128](https://arxiv.org/pdf/gr-qc/0612128)
