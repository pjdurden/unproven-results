# Fluctuating dark energy is lopsided: one sign has a fixed floor, the other is unbounded

- Hypothesis: #60 The cosmological constant fluctuates ([file](../../hypotheses/060-the-cosmological-constant-fluctuates.md), [Lean](../../formal/H060.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [060-fluctuating-dark-energy-is-lopsided-one-sign-has-a-fixed-flo-try2.lean](060-fluctuating-dark-energy-is-lopsided-one-sign-has-a-fixed-flo-try2.lean)

## Result

Every world satisfying the hypothesis has a sign s ∈ {+1, −1} with two properties. They hold at every epoch k.

1. **Floor.** Almost surely, s·ρ_Λ(k) ≥ −10·ρ_M(j)·√V(j) for every epoch j. So in one direction the dark energy can never go below a single constant. That constant comes from the matter density and causal-past volume at any chosen epoch, including the earliest. Under the FRW scaling, ρ_M√V stays bounded, so the floor is of Planck order and fixed for all cosmic time.
2. **No ceiling.** For every real C, the event s·ρ_Λ(k) > C has positive probability.

So the dark energy is skewed. The sign of the coupling decides which sign of ρ_Λ is capped, and the cap holds at all times. The other sign has no deterministic bound.

## How it follows from the hypothesis

1. Clause (1) gives, almost surely, ρ_Λ(k) = α(N_k − V_k)/V_k, where N_k is the number of atoms in the causal past.
2. Take s = sign(α), so that s·α = |α| (theorem `main`).
3. Clause (2) at epoch j gives α² ≤ 100·ρ_M(j)²·V(j). Taking square roots gives |α| ≤ 10·ρ_M(j)·√V(j) (lemma `alpha_le`). Clause (2) uses one coupling α for all epochs, so the bound from any epoch j controls every epoch k.
4. Atom counts are nonnegative, so (N_k − V_k)/V_k ≥ −1. Therefore s·ρ_Λ(k) = |α|(N_k − V_k)/V_k ≥ −|α| ≥ −10ρ_M(j)√V(j) almost surely (lemma `floor_part`).
5. Pick n > V_k + V_k|C|/|α|. Then |α|(n − V_k)/V_k > |C| ≥ C. Consider the cylinder set where shell k holds n atoms and all earlier shells are empty. On it, N_k = n. By `law`, its probability is a product of strictly positive Poisson weights, because the shell volumes are positive (`dVw_pos`).
6. Clause (1) fails only on a null set (`ae_iff`). So, up to a null set, the cylinder lies inside {C < s·ρ_Λ(k)}, and that event has positive probability (lemma `unb_part`).

## Why the hypothesis is needed

The floor needs two parts of the hypothesis together:
- **Clause (1):** dark energy is a scaled Poisson fluctuation (N − V)/V of a nonnegative atom count.
- **Clause (2):** comparability with a single coupling for all time, which fixes the size of the floor through ρ_M√V at any epoch.

The lack of a ceiling comes from the Poisson sprinkling having full support. A dark-energy field that is not tied to atom counts need not be skewed. The world W0, with ρ_Λ ≡ 0, satisfies every structural axiom of `World`. But there the event 0 < s·ρ_Λ is empty for either sign, so the Result fails (`needs`).

```lean
open MeasureTheory

/-- There is a sign `s` such that, at every epoch, `s * rhoL` is almost surely bounded
below by `-10 * rhoM j * sqrt (V j)` for every epoch `j`, while `s * rhoL` exceeds any
real `C` with positive probability. -/
def Result (w : World) : Prop :=
  ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
    (∀ j k : ℕ, ∀ᵐ ω ∂w.P, -(10 * w.rhoM j * Real.sqrt (w.V j)) ≤ s * w.rhoL k ω) ∧
    (∀ k : ℕ, ∀ C : ℝ, 0 < w.P {ω | C < s * w.rhoL k ω})
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**Match.** The two formal clauses line up with the English. The floor is ∀ j k, a.s. s·ρ_Λ(k) ≥ −10ρ_M(j)√V(j). The missing ceiling is ∀ k C, P(C < s·ρ_Λ(k)) > 0. The English adds some commentary that Result doesn't state, for example "under FRW scaling ρ_M√V stays bounded, so the floor is of Planck order." That remark is correct given `scaling` (t⁻²·t² ≈ const) and it overclaims nothing. I accept the match, with a minor quibble.

**From the wild part: no.** Result is a basic fact about any rescaled Poisson count, not a consequence of "Λ is causal-set noise."
- The floor is just N ≥ 0 ⇒ (N−V)/V ≥ −1, so s·ρ_Λ ≥ −|α|. Clause (2) is then used only to turn |α| into 10ρ_M√V by taking a square root. Calling that bound "comparability" is decoration.
- The missing ceiling is just the full support of the Poisson law, which `law` already assumes as a modelling axiom.
- The wild content is that this noise *is* dark energy and is ever-present at ~H². None of that is needed. Any quantity defined as α(N−V)/V has this lopsidedness.
- Physically the result says nothing. The floor sits at −|α|. The r.m.s. fluctuation is |α|/√V ~ ρ_M, so the floor is about √V ~ 10⁶¹ standard deviations below the typical value, at Planck density. It doesn't constrain anything observable.
- The "lopsided" framing comes from writing Λ ∝ (N−V)/V. Sorkin's heuristic is δΛ ~ ±1/√V, and the realizations used in practice (ADGS 2004, Zwane–Afshordi–Sorkin 2017) are effectively symmetric and mean-zero, as the search results confirm.
- The `needs` argument with W0 (ρ_Λ ≡ 0) only shows that clause (1) is used. It doesn't show that anything non-trivial follows from it.

**Novelty: known.** The skew and bounded-below support of a centred, normalised Poisson variable is textbook. In the causal-set Λ literature the sign question gets discussed, e.g. the remark in gr-qc/0612128 that half the fluctuations are negative and the suggestion of positive semi-definite variants. A Planck-scale floor like this doesn't show up as a result because it is trivially true and physically irrelevant. I did one search: "Sorkin fluctuating cosmological constant causal set Poisson asymmetry lower bound Lambda negative skew".

Verdict: don't keep it.

Sources:
- [A Strong Constraint on Ever-Present Lambda (gr-qc/0612128)](https://arxiv.org/pdf/gr-qc/0612128)
- [Everpresent Lambda – II: Structural Stability (1210.2589)](https://arxiv.org/pdf/1210.2589)
- [Zwane, Afshordi, Sorkin (1703.06265)](https://ar5iv.arxiv.org/html/1703.06265)
- [On cosmological constant in Causal Set theory (0706.0041)](https://arxiv.org/pdf/0706.0041)
- [Ahmed, Dodelson, Greene, Sorkin (astro-ph/0209274)](https://arxiv.org/abs/astro-ph/0209274)
