# Mirror dark matter at least doubles every visible mass level and the number of gauge forces

- Hypothesis: #81 A mirror universe shares our space ([file](../../hypotheses/081-a-mirror-universe-shares-our-space.md), [Lean](../../formal/H081.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [081-mirror-dark-matter-at-least-doubles-every-visible-mass-level-try3.lean](081-mirror-dark-matter-at-least-doubles-every-visible-mass-level-try3.lean)

## Result
Take any world where the mirror-matter hypothesis holds, and pick any mass value m. The full particle spectrum then contains at least twice as many species of mass m as the visible sector does. The total number of gauge forces is also at least twice the number of visible forces.

So each mass level you can measure in the lab, such as the electron's or the proton's, must have at least as many partners in the unseen sector as it has visible members. At least half of all forces act only on that sector. This is a counting prediction about the whole spectrum. It holds at every single mass, not only in total, so it is a sharper constraint than "there are some dark particles".

## How it follows from the hypothesis
1. A general counting lemma (`double_card`). Let S be a subset of T, and let g be one-to-one on S and send S into T \ S. Then the image g(S) has the same size as S (`card_image_of_injOn`). It does not overlap S, because its elements are not in S. Both S and g(S) lie inside T. So |S| + |S| = |S ∪ g(S)| ≤ |T|.
2. Mass levels. Fix m. Let S be the visible species of mass m, let T be all species of mass m, and let g = σ. S is inside T because visible species are species. σ is one-to-one on S because it is one-to-one on all visible species. For p in S, the twin σ p is a species and is not visible. By the equal-mass clause it has mass m, so σ p lies in T \ S. Step 1 then gives 2|S| ≤ |T|.
3. Forces. Let S be the visible forces, let T be all forces, and let g = τ. τ is one-to-one and sends each visible force to a non-visible force. Step 1 gives 2·|visible forces| ≤ |forces|.

## Why the hypothesis is needed
Without a mirror sector, nothing forces the spectrum or the gauge group to double. Take a world with two species {0, 1}, where 0 is visible and 1 is a dark species with all the dark matter, and a single force {0} that is visible. Every World axiom holds, including positive dark matter density. But 2 · 1 ≤ 1 fails for the forces, so Result is false.

```lean
def Result (w : World) : Prop :=
  (∀ m : ℝ, 2 * (w.ordinary.filter (fun p => w.mass p = m)).card ≤
      (w.species.filter (fun p => w.mass p = m)).card) ∧
  2 * w.ordinaryForces.card ≤ w.forces.card
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH fails.** Two parts of the English say more than Result does.
  - "At least half of all forces act only on that sector" is not in Result. Result only says 2·|ordinaryForces| ≤ |forces|, so at least half the forces are non-visible. It says nothing about what those forces couple to. The τ-image accounts for exactly |ordinaryForces| of them, so the mirror forces can be at most half of all forces, not "at least half". Any extra non-visible forces could couple to anything.
  - The headline "mirror dark matter at least doubles…" and the "lab-measurable mass levels (electron, proton)" framing add physical meaning the formal statement doesn't have. Species are just labels in a Finset.
- **FROM_WILD fails.** Result is a direct counting restatement of the hypothesis's definition: an injective twin map σ (and τ) from the visible set into its complement, preserving mass. That injection into the complement *is* the doubling. The proof is the standard fact |S| + |g(S)| ≤ |T| for an injective g sending S into T \ S. The wild parts are never used: mirror matter being the dark matter (the abundance clause), the mirror charges, and the cross-blindness conditions. The result rests only on "there exist injective, mass-preserving copies", which is the setup of the model, not something derived from it. The `notAlways` example only shows that a world without twins doesn't double. That's true by construction.
- **NOVELTY: KNOWN.** Exact mirror models use the gauge group G_SM × G′_SM and a mirror spectrum with the same masses and couplings. That doubling is the defining assumption of the model (Foot, Volkas, Berezhiani), not a prediction. Searched "mirror matter exact copy Standard Model gauge group G x G' doubled particle spectrum same masses". Relevant sources:
  - Foot's review: https://arxiv.org/pdf/astro-ph/0102294
  - Foot, "Experimental implications of mirror matter-type dark matter": https://arxiv.org/pdf/astro-ph/0309330
  - Mirror-sector portals / positronium experiment: https://arxiv.org/pdf/1005.4802
  - "Higgs Parity", a doubled SM where the mirror sector is not exactly degenerate: https://www.arxiv.org/pdf/1908.02756
- **Verdict:** not worth keeping. It's a tautological restatement of the model's assumption, and the English version claims more than the formal statement.

Sources:
- [Seven (and a half) reasons to believe in Mirror Matter](https://arxiv.org/pdf/astro-ph/0102294)
- [Experimental implications of mirror matter-type dark matter](https://arxiv.org/pdf/astro-ph/0309330)
- [Positronium Portal into Hidden Sector](https://arxiv.org/pdf/1005.4802)
- [arXiv:1908.02756](https://www.arxiv.org/pdf/1908.02756)
