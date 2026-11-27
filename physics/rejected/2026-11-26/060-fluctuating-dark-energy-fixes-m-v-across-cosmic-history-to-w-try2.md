# Fluctuating dark energy fixes ρ_M²·V across cosmic history to within a factor 10⁴

- Hypothesis: #60 The cosmological constant fluctuates ([file](../../hypotheses/060-the-cosmological-constant-fluctuates.md), [Lean](../../formal/H060.lean))
- Date: 2026-11-26
- Status: REJECTED
- Lean: [060-fluctuating-dark-energy-fixes-m-v-across-cosmic-history-to-w-try2.lean](060-fluctuating-dark-energy-fixes-m-v-across-cosmic-history-to-w-try2.lean)

## Result

Suppose dark energy is everpresent Λ, meaning one fixed coupling times the Poisson fluctuation of the number of spacetime atoms, and it stays comparable to the ambient density at every epoch. Then the expansion history itself is constrained. For any two epochs j and k,

ρ_M(j)² · V(j) ≤ 10⁴ · ρ_M(k)² · V(k).

So the matter density must follow the inverse square root of the causal-past 4-volume, ρ_M ∝ V^(-1/2), over the whole of cosmic time. The proportionality constant can drift by at most a factor 100 in ρ_M. A cosmology alone does not impose this. The FRW scaling in `World` lets ρ_M t² and V/t⁴ wander anywhere between arbitrary constants a and A, so ρ_M²V may vary by any factor (A/a)³. The hypothesis replaces that free range with a fixed factor 10⁴, whatever a and A are. For example, an era in which ρ_M t² jumps by more than 100 would be ruled out. Such a jump could come from a large change in the effective number of species or a burst of entropy injection. The claim is about the expansion history, not about the random dark energy, but it follows only from the dark-energy claim.

## How it follows from the hypothesis

1. Take the single coupling α ≠ 0 from the hypothesis. The key point is that α is the same at every epoch.
2. At epoch j, the lower half of the comparability clause gives ρ_M(j)²/100 ≤ α²/V(j). Multiply by V(j) > 0 to get ρ_M(j)²V(j)/100 ≤ α².
3. At epoch k, the upper half gives α²/V(k) ≤ 100 ρ_M(k)². Multiply by V(k) > 0 to get α² ≤ 100 ρ_M(k)² V(k).
4. Chain steps 2 and 3 through α². This removes the coupling and leaves ρ_M(j)²V(j) ≤ 10⁴ ρ_M(k)²V(k).

The sign-change clause and the Poisson law are not used. The result rests only on the claim that one fixed noise amplitude |α|/√V tracks ρ_M at all times.

## Why the hypothesis is needed

The world W2 meets every requirement of `World`. It has the same times, volumes and Poisson sprinkling as the other example worlds, and its FRW scaling holds with a = 1 and A = 1000. Its matter density is 1000/t² at the first epoch and 1/t² afterwards. That gives ρ_M(0)²V(0) = 10⁶ and ρ_M(1)²V(1) = 1, so the Result fails. Without the hypothesis, nothing ties the prefactor of ρ_M at one epoch to its prefactor at another.

```lean
open MeasureTheory

/-- The matter density tracks the inverse square root of the causal-past volume:
`ρ_M² V` at any epoch is at most `10⁴` times its value at any other epoch. -/
def Result (w : World) : Prop :=
  ∀ j k : ℕ, w.rhoM j ^ 2 * w.V j ≤ 10000 * (w.rhoM k ^ 2 * w.V k)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** Result says ρ_M(j)²V(j) ≤ 10⁴·ρ_M(k)²V(k) for all j and k. The English says the same thing: ρ_M ∝ V^(-1/2) with the constant allowed to drift by at most 100×. The (A/a)³ count of free range is right, since ρ_M²V = (ρ_M t²)²·(V/t⁴). The W2 counterexample (10⁶ vs 1) is valid. One problem: the title "Fluctuating dark energy fixes…" overstates the claim, because neither the fluctuation nor the Poisson law is used. The body admits this ("The sign-change clause and the Poisson law are not used"), so I let MATCH pass, just barely.
- **FROM_WILD: NO.** The proof uses only clause (2), and that clause says α²/V lies within 100× of ρ_M² for a fixed α. Multiply by V, chain both inequalities through the shared α², and you get ρ_M²V ≈ α² within 10⁴. That's two lines of algebra. The result just restates the hypothesis's own size bound with α eliminated. The wild part plays no role: dark energy being Poisson noise of spacetime atoms (clause 1, the Poisson `law`), and the sign changes (clause 3). Any hypothesis of the form "some fixed quantity divided by V tracks ρ_M²" gives the same result, whatever the physics behind it. The "fixed α" is put in by hand in the formalization, and the result inherits it. Nothing is derived.
- **NOVELTY: KNOWN.** The physics content (Λ ~ V^(-1/2) ~ H² ~ ρ_crit, so ρ²V ≈ const) is the original Everpresent Λ heuristic, which goes back to Sorkin in 1987. Reading it "backwards" as a constraint on ρ_M rather than on Λ is the same relation with the roles swapped, not a new result.
- **Searches:** "everpresent Lambda Sorkin Λ ~ V^{-1/2} ~ H^2 …". No source states the result in exactly this form (ρ_M²V within a fixed factor, read as a constraint on the expansion history). The sources below give the underlying relation:
  - [astro-ph/0209274](https://arxiv.org/abs/astro-ph/0209274) (Everpresent Λ)
  - [2009.02951](https://arxiv.org/pdf/2009.02951) (Λ ~ V^(-1/2) from √N Poisson fluctuations)
  - [1903.11544](https://arxiv.org/pdf/1903.11544) (Λ tracks the critical density, via ΔVΔΛ ~ 1)
  - [1703.06265](https://ar5iv.arxiv.org/html/1703.06265) (Λ ~ H²)
  - [2304.03819](https://arxiv.org/pdf/2304.03819) (2023 follow-up putting the model on firmer footing)
- **Verdict:** not worth keeping. It's a trivial algebraic consequence of a size-bound clause, restates a known relation, and doesn't depend on the wild claim.
