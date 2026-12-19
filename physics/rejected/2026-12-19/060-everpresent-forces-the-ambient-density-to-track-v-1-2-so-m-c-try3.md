# Everpresent Λ forces the ambient density to track V^(-1/2), so ρ_M can never rise 100-fold

- Hypothesis: #60 The cosmological constant fluctuates ([file](../../hypotheses/060-the-cosmological-constant-fluctuates.md), [Lean](../../formal/H060.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [060-everpresent-forces-the-ambient-density-to-track-v-1-2-so-m-c-try3.lean](060-everpresent-forces-the-ambient-density-to-track-v-1-2-so-m-c-try3.lean)

## Result
Take any cosmic history allowed by the framework in which the hypothesis holds. Then:

1. **Universal tracking.** The combination ρ_M² V is the same at all epochs to within a factor 10⁴. For every pair of epochs j and k, ρ_M(k)² V(k) ≤ 10⁴ ρ_M(j)² V(j). Equivalently, ρ_M √V agrees to within a factor 100 across all of cosmic history.
2. **No rebound of the ambient density.** For every pair of epochs j < k, ρ_M(k) < 100 ρ_M(j).

The plain FRW framework does not give either bound. Its scaling clause pins ρ_M t² and V/t⁴ only between arbitrary constants a and A. Under that clause the ambient density may drift or rebound by any fixed factor A/a.

## How it follows from the hypothesis
1. From the hypothesis, take the coupling α. Use only the comparability clause, α²/100 · ... more precisely ρ_M(k)²/100 ≤ α²/V(k) ≤ 100 ρ_M(k)² at every epoch. This is the physical claim that the Poisson noise of spacetime atoms always has the size of the ambient density.
2. Multiply the lower bound at epoch k by V(k) > 0. This gives ρ_M(k)² V(k) ≤ 100 α².
3. Multiply the upper bound at epoch j by V(j) > 0. This gives α² ≤ 100 ρ_M(j)² V(j).
4. Chain the two inequalities. The single coupling α is shared by all epochs, so it cancels and gives the tracking bound ρ_M(k)² V(k) ≤ 10⁴ ρ_M(j)² V(j). This is part 1.
5. The causal pasts nest, so V is strictly increasing: from V(i) < V(i+1), StrictMono gives V(j) < V(k) for j < k. Because ρ_M(j)² > 0, we get 10⁴ ρ_M(j)² V(j) < 10⁴ ρ_M(j)² V(k).
6. Combine steps 4 and 5 and divide by V(k) > 0. This gives ρ_M(k)² < (100 ρ_M(j))².
7. Both densities are positive, so ρ_M(k) < 100 ρ_M(j). This is part 2.

## Why the hypothesis is needed
The bounds come from one fact: a single fixed coupling α sets the dark-energy amplitude |α|/√V at every epoch, and the claim that this amplitude is always comparable to ρ_M then ties ρ_M to V^(-1/2) with one universal constant. Without the hypothesis, the World structure allows any constants in the FRW scaling.

The counterexample world Wb shows this. It has the same times, volumes and Poisson sprinkling as the satisfying world, but the ambient density is raised by a factor 1000 at epoch 1. It still satisfies every World axiom, with scaling constants a = 1 and A = 1000. In it ρ_M(1) = 1000/16 while ρ_M(0) = 1/4, so ρ_M(1) is not below 100 ρ_M(0), and the Result fails. So the bound is not a property of FRW scaling or of Poisson statistics. It comes from the everpresent-Λ comparability claim.

```lean
/-- Universal tracking of the ambient density by `V^(-1/2)`, and no 100-fold rebound
of the ambient density over cosmic history. -/
def Result (w : World) : Prop :=
  (∀ j k : ℕ, w.rhoM k ^ 2 * w.V k ≤ 10000 * (w.rhoM j ^ 2 * w.V j)) ∧
  (∀ j k : ℕ, j < k → w.rhoM k < 100 * w.rhoM j)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** Saying ρ_M√V stays within a factor of 100 is the same as ρ_M²V staying within 10⁴, so part 1 matches. Part 2 (ρ_M(k) < 100 ρ_M(j) for j < k) matches as stated. The line "plain FRW does not give either bound" is only commentary, and counterexample Wb backs it up as a formal statement.
- **Not from the wild part.** The proof never uses clause (1), which says dark energy is α·(N−V)/V, the Poisson noise of spacetime atoms. It also never uses clause (3), the sign changes. It uses only clause (2), ρ_M² /100 ≤ α²/V ≤ 100 ρ_M². That clause already says ρ_M ∝ V^(-1/2) with one fixed constant. Result 1 just removes α from it with two lines of algebra. Result 2 adds that V is increasing, which is a modelling assumption (nested pasts). So the Result restates a fitted bound inside the hypothesis. It is not a consequence of the claim that Λ is causal-set noise. Put another way, any hypothesis of the form "X ~ ρ_M within a factor of 10, where X = c/√V" gives the same theorem, whatever the physics behind it.
- **Physically empty.** In real FRW, ρ_M ~ t⁻² and V ~ t⁴, so ρ_M√V ~ constant automatically. The Result only looks non-trivial because the World axioms deliberately leave the scaling constants a and A free. Part 2 ("the density never rebounds 100-fold") is just ordinary monotone dilution of the density.
- **Known.** The core heuristic of Ahmed–Dodelson–Greene–Sorkin is Λ ~ V^(-1/2) ~ H² ~ ρ, with Λ "everpresent" and tracking the ambient density. The Result is that tracking relation with explicit factors.
- **Searches.** One web search on everpresent Λ, the V^(-1/2) / H² tracking, and the 2002 authors. The search results did not state the V^(-1/2) scaling word for word. The H² tracking is confirmed in the sources below, and V^(-1/2) ~ H² is the standard step in the original paper.
  - [Everpresent Λ (astro-ph/0209274)](https://arxiv.org/abs/astro-ph/0209274)
  - [ar5iv HTML version](https://ar5iv.labs.arxiv.org/html/astro-ph/0209274)
  - [Sorkin commentary, 0710.1675](https://www.arxiv.org/pdf/0710.1675)
  - [Zwane–Afshordi–Sorkin, 1703.06265](https://ar5iv.arxiv.org/html/1703.06265)
  - [Aspects of Everpresent Λ I, 2304.03819](https://arxiv.org/html/2304.03819v2)
  - [A Strong Constraint on Ever-Present Lambda, gr-qc/0612128](https://arxiv.org/pdf/gr-qc/0612128)
- **Verdict:** don't keep it.
