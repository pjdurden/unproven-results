# Everpresent Λ is one-sided: a sharp floor that is reached at every epoch, and no ceiling

- Hypothesis: #60 The cosmological constant fluctuates ([file](../../hypotheses/060-the-cosmological-constant-fluctuates.md), [Lean](../../formal/H060.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [060-everpresent-is-one-sided-a-sharp-floor-that-is-reached-at-ev-try2.lean](060-everpresent-is-one-sided-a-sharp-floor-that-is-reached-at-ev-try2.lean)

## Result

In any world where the hypothesis holds, the dark-energy density has a fixed orientation `s = ±1` and a fixed positive constant `C`. At every epoch `k` the following three things are true:

1. Almost surely, `s · ρ_Λ ≥ −C`. So on one side, dark energy has a hard floor of size `C`, and that floor is the same at every cosmic epoch.
2. The floor is reached exactly. With positive probability, `s · ρ_Λ = −C`.
3. There is no bound on the other side. For every `M`, the event `s · ρ_Λ > M` has positive probability.

Physically, Poisson noise of spacetime atoms can only make the dark energy skewed, never symmetric. The deficit side is capped, because the causal past cannot hold fewer than zero atoms. The cap is reached when the past is empty. The excess side is unbounded, because any number of atoms can be sprinkled into the past. Which side is capped depends only on the sign of the coupling.

## How it follows from the hypothesis

1. From clause (2) of the hypothesis, `α ≠ 0`. Set `s = sign α`, so `s·α = |α|`, and set `C = |α| > 0`.
2. From `law`, every shell volume `dV V i` is positive (by `hV` and `hVgrow`). So every Poisson weight is positive, and every cylinder set that fixes the shell counts up to epoch `k` has positive probability.
3. From clause (1), almost surely `s·ρ_Λ(k) = |α|·(N_k − V_k)/V_k`, where `N_k = cnt k ≥ 0`. Since `N_k ≥ 0`, we get `(N_k − V_k)/V_k ≥ −1`, which gives the floor `−|α|`.
4. On the cylinder where every shell up to `k` is empty, `N_k = 0`. So almost surely on that cylinder, `s·ρ_Λ(k) = −|α|` exactly. The cylinder has positive probability by step 2, and monotonicity up to null sets (`measure_mono_ae`) carries this over to the event `s·ρ_Λ = −C`.
5. Given `M`, pick a natural number `n > V_k + (|M|/|α|)·V_k`. On the cylinder where every shell up to `k` holds `n` atoms, `N_k ≥ n`. So `(N_k − V_k)/V_k > |M|/|α|`, which gives `s·ρ_Λ(k) > |M| ≥ M` almost surely there. The cylinder has positive probability by step 2, and this gives the unbounded side.

## Why the hypothesis is needed

The world `W0` has dark energy identically zero. It satisfies every FRW and Poisson axiom, but `Result` fails there. The event `s·0 = −C` with `C > 0` is empty, so it has probability zero. The skewness comes from two parts of the wild claim working together. The first is that dark energy is a nonzero multiple of the atom-count fluctuation: the floor comes from `N ≥ 0`, and the floor is reached by the empty past. The second is the Poisson law of the sprinkling, which gives positive probability both to the empty past and to arbitrarily crowded pasts.

```lean
open MeasureTheory

/-- The dark energy is one-sided: for a fixed orientation `s = ±1` and a fixed `C > 0`,
at every epoch `s * rhoL ≥ -C` almost surely, the value `-C` is taken with positive
probability, and `s * rhoL` exceeds any bound `M` with positive probability. -/
def Result (w : World) : Prop :=
  ∃ s C : ℝ, (s = 1 ∨ s = -1) ∧ 0 < C ∧ ∀ k : ℕ,
    (∀ᵐ ω ∂w.P, -C ≤ s * w.rhoL k ω) ∧
    0 < w.P {ω | s * w.rhoL k ω = -C} ∧
    ∀ M : ℝ, 0 < w.P {ω | M < s * w.rhoL k ω}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**1. MATCH.** The three numbered claims match `Result` exactly: a fixed sign s = ±1, a fixed C > 0, at every epoch an almost-sure floor at −C, positive probability of sitting exactly on the floor, and positive probability above any M. The "Physically…" paragraph goes further, with phrases like "never symmetric" and "which side is capped depends only on the sign of the coupling". But those follow directly from the floor-but-no-ceiling statement, so I don't count them as overclaiming.

**2. FROM_WILD: NO.** Once clause (1) is assumed, ρ_Λ(k) is almost surely α·(N_k − V_k)/V_k, a scaled and shifted Poisson variable. `Result` then says only three things about a Poisson count with mean V > 0:
- N ≥ 0,
- P(N = 0) = e^{−V} > 0,
- the support has no upper bound.

That is basic probability, and it comes from the `law` modelling field plus the fact that cnt is a natural number. Clauses (2) (comparable to ρ_M) and (3) (sign changes) are never used. Clause (1) is used only by substitution. The "wild" content, that this fluctuation really is the dark energy and is comparable to the ambient density, does no work. The no-hypothesis counterexample (W0) only shows that you need *some* nonzero affine Poisson functional. It doesn't show that the physics matters.

The result is also physically empty:
- The floor sits at −|α|, but the r.m.s. size is |α|/√V. So the floor is about √V ≈ 10^120 standard deviations away. Reaching it needs an empty causal past, with probability e^{−V} ≈ e^{−10^240}.
- The skew is the Poisson skewness 1/√V ≈ 10^−120, which is unobservable. The literature uses a Gaussian approximation for exactly this reason.
- "The same floor at every epoch" is an artefact of the formalisation fixing the coupling α as a constant. It is not a prediction.

**3. NOVELTY: KNOWN.** That a Poisson count is nonnegative, unbounded above and positively skewed is textbook material. On the everpresent-Λ side, the Ahmed–Sorkin paper (Everpresent Λ II) already notes that the sign is random "with a slight bias toward positive values". I found no paper that states the "sharp floor" form, because it is trivial and irrelevant to the physics. Search run: "everpresent Lambda causal set fluctuation skewness Poisson asymmetric sign distribution".

Sources:
- [Everpresent Lambda (astro-ph/0209274)](https://arxiv.org/pdf/astro-ph/0209274)
- [Everpresent Lambda II: Structural Stability (1210.2589)](https://ar5iv.arxiv.org/html/1210.2589)
- [A Strong Constraint on Ever-Present Lambda (gr-qc/0612128)](https://arxiv.org/pdf/gr-qc/0612128)
- [Fluctuations and Correlations in Causal Set Theory (2407.03395)](https://arxiv.org/pdf/2407.03395)
- [2304.03819](https://arxiv.org/abs/2304.03819v2)
- [Topology change and the Gauss–Bonnet term in causal set theory (2611.06102)](https://arxiv.org/pdf/2611.06102)

Verdict: not worth keeping.
