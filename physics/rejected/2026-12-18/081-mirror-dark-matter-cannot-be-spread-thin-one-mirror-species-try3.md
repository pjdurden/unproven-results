# Mirror dark matter cannot be spread thin: one mirror species carries at least a 1/N share

- Hypothesis: #81 A mirror universe shares our space ([file](../../hypotheses/081-a-mirror-universe-shares-our-space.md), [Lean](../../formal/H081.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [081-mirror-dark-matter-cannot-be-spread-thin-one-mirror-species-try3.lean](081-mirror-dark-matter-cannot-be-spread-thin-one-mirror-species-try3.lean)

## Result
Let N be the number of visible (ordinary) species. Then some single dark species carries at least a fraction 1/N of the whole dark-matter density. That species also has exactly the mass of some visible particle and is neutral under every visible force.

This rules out any dark sector in which the density is spread over many species, each holding a small share. If the visible sector has only a few stable species, the dark matter must be dominated by one of them (mirror hydrogen, for example). That dominant species is then a dark atom whose mass is already known from the visible spectrum. The bound is quantitative, and the hypothesis has to fix where the density sits for it to hold. Dark-matter positivity and the definition of the dark sector do not give it on their own.

## How it follows from the hypothesis
1. Unpack the hypothesis to get the twin map σ, with σ p non-ordinary for every visible p. It also gives equal masses, twins blind to all ordinary forces, and Σ_{p visible} abundance(σ p) = dmDensity.
2. N > 0, because the visible sector is nonempty.
3. Suppose the result fails. Then every twin σ p has abundance below dmDensity/N. If some twin did not, then σ p itself would satisfy the result: it is non-ordinary, has the mass of p, and has zero ordinary charges.
4. Sum the strict inequalities over the nonempty visible sector. This gives Σ abundance(σ p) < N · (dmDensity/N) = dmDensity.
5. By the hypothesis the left side equals dmDensity, so dmDensity < dmDensity, which is a contradiction.

## Why the hypothesis is needed
Take a world with one visible species and two dark species, each with abundance 1, so dmDensity = 2 and N = 1. The result needs a dark species with abundance at least 2/1 = 2, and neither has more than 1. Without the claim that mirror twins of the visible species hold all the dark matter, the density can be split over arbitrarily many species, and the 1/N bound fails.

```lean
/-- Some single dark species carries at least a `1/N` share of the dark-matter density,
where `N` is the number of visible species; that species has the mass of a visible
particle and no charge under any visible force. -/
def Result (w : World) : Prop :=
  ∃ q ∈ w.species \ w.ordinary,
    w.dmDensity / (w.ordinary.card : ℝ) ≤ w.abundance q ∧
    (∃ p ∈ w.ordinary, w.mass q = w.mass p) ∧
    ∀ f ∈ w.ordinaryForces, w.charge q f = 0
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH fails.** The Lean Result is weak: some dark species q has abundance ≥ dmDensity/N, has the mass of some visible species, and has zero charge under the visible forces. The English goes further than that in four ways.
  - It says the result "rules out any dark sector in which the density is spread over many species." It doesn't. The density can still be spread evenly over N dark species.
  - It says the dark matter "must be dominated by one of them." A 1/N share is not domination unless N is tiny.
  - It names "mirror hydrogen, for example." The model has nothing about stability, atoms or binding. N counts every species labelled ordinary, not stable species.
  - The literature points the other way: mirror BBN predicts mirror helium dominates and mirror hydrogen is a minor part ([Foot & Volkas astro-ph/0407522](https://arxiv.org/pdf/astro-ph/0407522); [Roux & Cline 2001.11504](https://arxiv.org/pdf/2001.11504); [Ciarcelluti & Foot 1003.0880](https://www.arxiv.org/abs/1003.0880)).
  - So the English's physics example is wrong even on its own terms.
- **FROM_WILD fails.** The proof is the averaging (pigeonhole) principle applied to the last conjunct of the Hypothesis: a sum of N nonnegative terms equals D, so one term is ≥ D/N. The mass and zero-charge clauses of Result are copied straight from Hypothesis conjuncts.
  - The physics content of the mirror idea plays no part: separate gauge forces, mirror charges equal to the ordinary ones, injectivity of τ, and the existence of mirror forces.
  - The only part that does any work is the stipulation that the dark matter splits into N twin buckets. That is a modelling choice, and given it the result is elementary arithmetic.
  - The "why the hypothesis is needed" counterexample only shows that the averaging needs a premise fixing the number of summands. It doesn't show that anything about mirror physics is being used.
- **NOVELTY: KNOWN.** This is the standard averaging/pigeonhole argument. Mirror-matter papers already say the dark matter consists of mirror copies of the ordinary species, with known masses, and they give specific predictions of which species dominate (mirror He). I found no separate "1/N" statement in the literature, but none is needed: it is a one-line consequence of known mathematics. Search used: "mirror dark matter dominated by mirror hydrogen helium abundance mirror atoms Foot".
- **Verdict: not worth keeping.** The result is a trivial pigeonhole corollary, and the English oversells it with a physically wrong example.
