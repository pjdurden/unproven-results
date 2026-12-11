# Causal-set dark energy fixes matter density times the square root of the causal-past volume to within a factor 100

- Hypothesis: #60 The cosmological constant fluctuates ([file](../../hypotheses/060-the-cosmological-constant-fluctuates.md), [Lean](../../formal/H060.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [060-causal-set-dark-energy-fixes-matter-density-times-the-square-try1.lean](060-causal-set-dark-energy-fixes-matter-density-times-the-square-try1.lean)

## Result

For every pair of epochs j and k,

  ρ_M(j)² · V(j) ≤ 10⁴ · ρ_M(k)² · V(k).

Equivalently, ρ_M · √V stays within a factor 100 over all of cosmic history, where V is the 4-volume of the causal past.

FRW scaling alone (ρ_M ~ t⁻², V ~ t⁴, each up to constant factors) only makes ρ_M √V bounded. The ratio between its largest and smallest values over history can be any finite number. For example, the coefficient in ρ_M ∝ t⁻² is allowed to jump by any amount between eras. The fluctuating-Λ hypothesis rules this out. It predicts that the coefficient never drifts by more than a factor 100 over the whole history, and that is a test of the cosmic expansion history itself.

## How it follows from the hypothesis

1. Unpack the hypothesis to get the coupling α. Keep only clause (2): for every epoch, α²/V lies between ρ_M²/100 and 100 ρ_M².
2. At epoch j, the lower bound ρ_M(j)²/100 ≤ α²/V(j), multiplied by V(j) > 0, gives ρ_M(j)² V(j) ≤ 100 α².
3. At epoch k, the upper bound α²/V(k) ≤ 100 ρ_M(k)², multiplied by V(k) > 0, gives α² ≤ 100 ρ_M(k)² V(k).
4. Chaining the two and removing α gives ρ_M(j)² V(j) ≤ 10⁴ ρ_M(k)² V(k). The fixed coupling ties every epoch to every other epoch.

## Why the hypothesis is needed

The world W2 below has the same Poisson sprinkling, time grid t = 2^(k+1) and V = t⁴ as the satisfying model. Its matter density is ρ_M = c_k / t², with c_0 = 1 and c_k = 1000 for k ≥ 1. This meets every FRW scaling requirement with a = 1 and A = 1000. In this world ρ_M² V = c_k², which is 1 at epoch 0 and 10⁶ at epoch 1. That breaks the factor-10⁴ bound, so the Result fails. Without one fixed coupling that matches the Poisson fluctuation to the ambient density at every epoch, nothing prevents this drift.

```lean
/-- Matter density times the square root of the causal-past 4-volume is constant over
cosmic history up to a factor 100 (stated in squared form). -/
def Result (w : World) : Prop :=
  ∀ j k : ℕ, w.rhoM j ^ 2 * w.V j ≤ 10000 * (w.rhoM k ^ 2 * w.V k)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- MATCH: The displayed inequality ρ_M(j)²V(j) ≤ 10⁴ρ_M(k)²V(k) for all j, k is exactly the Lean `Result`, and "ρ_M√V within a factor 100" is an equivalent way to say it. The surrounding English goes further than the theorem, though. The title says "causal-set dark energy fixes…", and the text calls the result "a test of the cosmic expansion history itself" and says the hypothesis "rules this out". Those are claims about physical content and testability, and the formal statement doesn't carry them. Also, the W2 counterexample is only described in prose. It is not among the Lean artifacts shown (only W0 and W1 are defined), so the claim that the hypothesis is needed has not been checked by Lean. Since I'm unsure, this counts as NO.
- FROM_WILD: The proof uses only clause (2). It drops clause (1), the claim that dark energy actually is the Poisson fluctuation α(N−V)/V, and it drops clause (3), the sign changes. Clause (2) is a bare modelling constraint, rhoM² ≍ α²/V within ×100, with α the same at every epoch. Removing α from two instances of that constraint gives the Result in one step. So the Result is just clause (2) restated, and none of the Poisson or causal-set structure (cnt, P, law, rhoL) is used. Nothing about "dark energy is Poisson noise of spacetime atoms" is involved. You could swap in any hypothesis that says "ρ_M ≍ C/√V for a fixed C" and get the same theorem. Also, the factors 10 and 100 were chosen by whoever wrote the formalization. They are not predictions, so the "within a factor 100" claim has no physics behind it.
- NOVELTY: This is the textbook everpresent-Λ argument. Poisson fluctuations give ΔV ~ √V, so Λ ~ 1/√V. That is of order H² ~ ρ, so Λ tracks the ambient density, which means ρ√V ≈ constant. Sorkin had it by around 1991, and Ahmed–Dodelson–Greene–Sorkin (2002) give it explicitly. The Result is that standard scaling relation with an arbitrary constant attached. Search: "Sorkin everpresent Lambda fluctuation Lambda ~ 1/sqrt(V) ~ H^2 causal set prediction".
- Verdict: not worth keeping. It's a trivial algebraic consequence of a modelling clause, the physics involved is already known, and the English oversells it as a test of the expansion history.

Sources:
- [Everpresent Lambda (astro-ph/0209274)](https://arxiv.org/pdf/astro-ph/0209274)
- [arXiv:0710.1675](https://ar5iv.labs.arxiv.org/html/0710.1675)
- [The causal set approach to quantum gravity (1903.11544)](https://arxiv.org/pdf/1903.11544)
- [A Strong Constraint on Ever-Present Lambda (gr-qc/0612128)](https://arxiv.org/pdf/gr-qc/0612128)
- [arXiv:1703.06265](https://arxiv.org/abs/1703.06265)
- [Out of Nowhere (2009.02951)](https://arxiv.org/pdf/2009.02951)
