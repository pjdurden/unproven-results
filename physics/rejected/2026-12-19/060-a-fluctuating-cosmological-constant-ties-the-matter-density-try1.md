# A fluctuating cosmological constant ties the matter density to the causal-past volume: ρ_M²·V stays constant within a factor 10⁴

- Hypothesis: #60 The cosmological constant fluctuates ([file](../../hypotheses/060-the-cosmological-constant-fluctuates.md), [Lean](../../formal/H060.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [060-a-fluctuating-cosmological-constant-ties-the-matter-density-try1.lean](060-a-fluctuating-cosmological-constant-ties-the-matter-density-try1.lean)

## Result
In every world where the hypothesis holds, take any two epochs j and k. The ambient density ρ_M and the 4-volume V of the observer's causal past then satisfy

ρ_M(j)² · V(j) ≤ 10⁴ · ρ_M(k)² · V(k).

So over all of cosmic history, ρ_M · √V can drift by at most a factor of 100. The matter-plus-radiation density must follow V^(-1/2) at every epoch, from the earliest to the latest. Ordinary FRW scaling (ρ_M ~ t⁻², V ~ t⁴) only bounds this quantity by constants that can be arbitrarily far apart. The hypothesis pins it to a universal window. The statement mentions only the background geometry and matter: no dark energy, no randomness and no coupling constant appear in it.

## How it follows from the hypothesis
1. Take the coupling α ≠ 0 from the hypothesis, together with its comparability clause (2). For every epoch, ρ_M²/100 ≤ α²/V ≤ 100·ρ_M².
2. Apply the lower bound at epoch j and multiply by V(j) > 0. This gives (ρ_M(j)²/100)·V(j) ≤ α².
3. Apply the upper bound at epoch k and multiply by V(k) > 0. This gives α² ≤ 100·ρ_M(k)²·V(k).
4. Chain steps 2 and 3. The epoch-independent constant α² drops out, leaving (ρ_M(j)²/100)·V(j) ≤ 100·ρ_M(k)²·V(k).
5. Multiply by 100 to get ρ_M(j)²V(j) ≤ 10⁴·ρ_M(k)²V(k).

The physics: the r.m.s. dark energy is |α|/√V, set by Poisson noise in the number of spacetime atoms. Because one fixed coupling controls the noise at every epoch, and that noise must stay comparable to ρ_M at every epoch, the matter history is forced onto the √N law.

## Why the hypothesis is needed
The World axioms only require a ≤ ρ_M t² ≤ A and a ≤ V/t⁴ ≤ A for some constants. The counterexample W2 keeps the honest Poisson sprinkling, times and volumes of the satisfiable model. Its only change is that the matter density at epoch 0 is boosted by a factor 1000, which still fits the FRW scaling with a = 1 and A = 1000. In the baseline model ρ_M²V = 1 at every epoch. After the boost, ρ_M(0)²V(0) = 10⁶ while ρ_M(1)²V(1) = 1, which breaks the factor 10⁴ bound. So the bound comes from the fixed-coupling Poisson dark energy, not from the background kinematics.

```lean
/-- Over all of cosmic history, `rhoM^2 * V` (the square of matter density times the
square root of the causal-past 4-volume) varies by at most a factor `10^4`. -/
def Result (w : World) : Prop :=
  ∀ j k : ℕ, w.rhoM j ^ 2 * w.V j ≤ 10000 * (w.rhoM k ^ 2 * w.V k)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**Match.** The formula in Result matches the English inequality, but the surrounding text claims more than it delivers. The title says "a fluctuating cosmological constant ties the matter density to the causal-past volume", and the "physics" paragraph says the matter history is "forced onto the √N law". Neither the fluctuation nor the Poisson structure is used. The docstring is also wrong: it calls ρ_M²·V "the square of matter density times the square root of the 4-volume", but ρ_M²·V is the square of ρ_M·√V. Because I'm unsure, the answer is NO.

**From wild.** Result is just clause (2) with α eliminated: ρ_M²/100 ≤ α²/V ≤ 100·ρ_M², taken at two epochs and chained. Nothing else is used:
- not clause (1) (dark energy equals α times the Poisson fluctuation),
- not clause (3) (sign changes),
- not the Poisson law `law`, and not P at all.

So the "wild" part (dark energy as Poisson noise of spacetime atoms) is decorative. All the proof needs is the modelling choice that one fixed constant α makes α/√V comparable to ρ_M within a factor of 10. That is a restatement of the comparability assumption, ρ_M ~ |α|/√V, with the arbitrary factor 10 squared twice to give 10⁴.

The "why the hypothesis is needed" argument is also weak. The FRW axioms already bound ρ_M²V/t⁰ between a³ and A³ (by an a·A-type ratio) in every world, so ρ_M²V is already confined to a world-dependent band. The hypothesis only swaps that band for the hand-picked number 10⁴, a choice made in the formalization rather than a consequence of the physics.

**Novelty.** The scaling Λ ~ 1/√V ~ H² ~ ρ_crit ("everpresent Λ", always comparable to the ambient density) is the original Sorkin / Ahmed–Dodelson–Greene–Sorkin heuristic. ρ_M·√V ≈ constant is the same statement read in reverse, so it is known.

Searched: "Sorkin cosmological constant fluctuation Λ ~ V^{-1/2} everpresent Λ comparable to matter density H²". Sources:
- [Ahmed, Dodelson, Greene, Sorkin, Everpresent Λ (astro-ph/0209274)](https://arxiv.org/abs/astro-ph/0209274) ([ar5iv](https://ar5iv.labs.arxiv.org/html/astro-ph/0209274))
- [Sorkin, arXiv:0710.1675](https://www.arxiv.org/pdf/0710.1675)
- [Everpresent Lambda II (1210.2589)](https://arxiv.org/pdf/1210.2589)
- [Zwane–Afshordi–Sorkin (1703.06265)](https://ar5iv.arxiv.org/html/1703.06265)
- [Das–Nasiri–Yazdi review (2304.03819)](https://arxiv.org/html/2304.03819v2)
- [A Strong Constraint on Ever-Present Lambda (gr-qc/0612128)](https://arxiv.org/pdf/gr-qc/0612128)

**Verdict:** don't keep it. It is a trivial algebraic restatement of an assumption and doesn't depend on the wild part of the hypothesis.
