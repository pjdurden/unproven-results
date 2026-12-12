# Mirror dark matter couples to hidden forces at least as strongly as visible matter couples to visible forces

- Hypothesis: #81 A mirror universe shares our space ([file](../../hypotheses/081-a-mirror-universe-shares-our-space.md), [Lean](../../formal/H081.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [081-mirror-dark-matter-couples-to-hidden-forces-at-least-as-stro-try3.lean](081-mirror-dark-matter-couples-to-hidden-forces-at-least-as-stro-try3.lean)

## Result
Call a force *dark* if it is not one of the visible forces and no visible species carries any charge under it, so no visible probe can detect it. Under the mirror-matter hypothesis, the following inequality holds. Add up the squared couplings of the dark species to the dark forces, over every such pair. That total is at least the matching total of squared couplings of the visible species to the visible forces:

  ∑_{p visible} ∑_{f visible} charge(p,f)² ≤ ∑_{q dark species} ∑_{g dark force} charge(q,g)².

So if any visible particle carries any gauge charge, the dark matter cannot be collisionless. It must have its own gauge interactions, which no visible-sector instrument can detect, and their total strength is at least that of the visible interactions.

## How it follows from the hypothesis
1. Write the visible double sum as one sum over pairs (p, f) in `ordinary ×ˢ ordinaryForces`.
2. Charge copying: for each pair, charge(p,f) = charge(σp, τf). This rewrites the sum as a sum of charge(σp, τf)².
3. The pair map (p,f) ↦ (σp, τf) is injective on this product, because σ and τ are each injective on their domains. So the sum equals the sum of charge(y.1, y.2)² over the image of the pair map.
4. Each image pair lands in (dark species) × (dark forces). σp is non-ordinary. τf is not a visible force. Visible particles are blind to τf, so τf is truly dark.
5. Every term is a square, so it is nonnegative. A sum over a subset is therefore at most the sum over the whole product (dark species) × (dark forces). Splitting that product sum back into a double sum gives the right-hand side.

## Why the hypothesis is needed
Take a world with visible species 0, dark species 1, a single force 0 that is visible, and every charge equal to 1. Visible matter has total squared coupling 1. There is no non-visible force at all, so the dark side of the inequality is 0, and 1 ≤ 0 fails. The dark matter density is still positive, so this is a legitimate World. What breaks the inequality is the missing mirror force sector.

```lean
open Classical in
/-- Dark forces: non-visible forces under which every visible species is neutral,
so that no visible probe can feel them. -/
def darkForces (w : World) : Finset ℕ :=
  (w.forces \ w.ordinaryForces).filter (fun g => ∀ p ∈ w.ordinary, w.charge p g = 0)

/-- The total squared coupling of dark species to dark forces is at least the total squared
coupling of visible species to visible forces. -/
def Result (w : World) : Prop :=
  ∑ p ∈ w.ordinary, ∑ f ∈ w.ordinaryForces, (w.charge p f) ^ 2 ≤
  ∑ q ∈ w.species \ w.ordinary, ∑ g ∈ darkForces w, (w.charge q g) ^ 2
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The inequality in the English text is the Result, written correctly. The interpretive paragraph goes further than the Result in two ways:
  - "The dark matter cannot be collisionless" is not something this model can state. It has no scattering, no mediators and no self-interaction. It only contains charge labels. Even the weaker claim "dark matter has its own gauge interactions" holds only when the visible sum is strictly positive. The Result does not assert that.
  - "Total strength" means the sum of squared charges over the index sets. That is a bookkeeping quantity, not a physical interaction strength. It ignores coupling constants, how the forces act, and multiplicities.
- **FROM_WILD.** The Result restates the Hypothesis. The Hypothesis already says three things: mirror particles carry exactly the same charges under mirror forces as ordinary particles carry under ordinary forces; the mirror particles are non-ordinary; and ordinary particles are blind to mirror forces. Together these put every mirror force in the `darkForces` filter. The proof just reindexes the sum through an injective map (σ,τ) and drops nonnegative terms. Nothing physically bold is used beyond the assumed copy of charges. The "Why the hypothesis is needed" counterexample only shows that a world with no extra forces fails, which is trivial. The abundance and dark-matter clauses of the Hypothesis (the actual wild claim "mirror matter IS the dark matter") are never used. The Result only depends on the charge-copying modelling assumption.
- **NOVELTY.** Mirror dark matter is defined as an exact copy of the Standard Model, including mirror gauge forces with identical couplings. That is why the literature already treats it as self-interacting and dissipative (mirror electromagnetism, a mirror plasma). So the Result is part of the definition, not a new finding. Sources: Foot's review [arXiv:1401.3965](https://arxiv.org/pdf/1401.3965v1); Foot & Silagadze [arXiv:1306.1305](https://www.arxiv.org/pdf/1306.1305); dissipative mirror halos [arXiv:1707.02528](https://arxiv.org/abs/1707.02528v2), [arXiv:1303.1727](https://www.arxiv.org/abs/1303.1727v2), [arXiv:1208.6022](https://arxiv.org/abs/1208.6022). I ran one search: "mirror dark matter self-interacting dissipative mirror electromagnetism same coupling Foot".
- **Verdict:** don't keep it. The Result repeats the Hypothesis's charge-copying clause, and the physics claim drawn from it is already the textbook definition of mirror dark matter.
