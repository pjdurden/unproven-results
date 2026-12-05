# Composite fermions made of fewer preon species force some species to occur at least three times

- Hypothesis: #69 Quarks and electrons are composite ([file](../../hypotheses/069-quarks-and-electrons-are-composite.md), [Lean](../../formal/H069.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [069-composite-fermions-made-of-fewer-preon-species-force-some-sp-try3.lean](069-composite-fermions-made-of-fewer-preon-species-force-some-sp-try3.lean)

## Result
Take the twelve quarks and leptons (three generations, four types each) and count every constituent, including repeats. Under the hypothesis, at least one basic species occurs three or more times in total. This fails in the Standard Model picture, where every basic field occurs exactly once.

## How it follows from the hypothesis
1. For a multiset of basic fields, its size equals the sum of its counts over all basic species (`card_eq_sum_count`).
2. Compositeness says each of the 12 fermions has at least 2 constituents. So the total number of constituents in all 12 fermions is at least 24.
3. Swap the order of summation. The total equals the sum over basic species b of N(b), the number of times b occurs across all fermions.
4. A species that no fermion uses has N(b) = 0 (`count_eq_zero_of_not_used`). So the total is a sum over the used species only.
5. Suppose, for contradiction, that N(b) ≤ 2 for every b. Then the total is at most 2 times the number of used species. By the second clause of the hypothesis, that number is at most 11, so the total is at most 22. This contradicts the bound of 24 from step 2.

## Why the hypothesis is needed
Both clauses are used, and neither is enough alone.
- In `elementaryWorld`, each fermion is its own pointlike field. Every species occurs exactly once, so the result fails (`needs`).
- With only "fewer than 12 species", fermions that are single fields give just 12 constituents spread over 11 species. That forces some species to occur twice, but not three times.
- With only compositeness, the 24 constituents (12 fermions with 2 each) can use 24 separate species, so each species occurs at most twice.

The bound of three comes from 2 × 12 > 2 × 11. The factor 2 on the left comes from compositeness. The 11 on the right comes from having fewer species than fermions.

```lean
/-- Some basic species occurs, counted with multiplicity, at least three times among the
constituents of the twelve observed quarks and leptons. -/
def Result (w : World) : Prop :=
  ∃ b : Fin w.nBasic, 3 ≤ ∑ f : Fermion, (w.content f).count b
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English says the same thing as `Result`: when you count constituents with repeats across all 12 fermions, some basic species shows up at least 3 times. The SM contrast is also accurate: in `elementaryWorld` every species occurs exactly once. The "Why the hypothesis is needed" section uses fair counterexamples. One caveat: the "only fewer species" example uses single-field fermions, which is one model and not the general case under that clause. But it is only there to show the bound is sharp, so it doesn't overclaim.
- **From the wild part: no.** This is the pigeonhole principle applied to the definition of `Hypothesis`. The hypothesis was written as two counting conditions: each fermion has at least 2 constituents, and fewer than 12 species are used. 24 items placed into at most 11 boxes puts at least 3 in some box. The physics doesn't enter anywhere. Nothing about charge, mass, radius, compositeness scale or generation structure is used. The result only re-expresses the encoded definition as a weaker combinatorial statement, so the hypothesis is used in a trivial way. It also says nothing physically useful. In real preon models (rishons: 2 species plus their antiparticles building 3-preon states) a species appears dozens of times. "At least 3" is a weak bound, can't be tested, and doesn't separate preon models from one another. It is also no closer to experiment: the 7 TeV contact-scale bounds concern `radius`/Λ, and the Result never touches them.
- **Novelty: known.** It is elementary pigeonhole. The preon literature already treats economy, meaning a few preons reused across many fermions, as the whole motivation: Wikipedia says preon models postulate "fewer fundamental particles" than the SM, and the rishon model builds every fermion from 2 preons plus antipreons. My search ("preon models fewer constituents ... counting pigeonhole rishon") found no paper stating this exact bound, which is expected because it is too trivial to publish.
- **Verdict:** Don't keep it. The Lean is correct but the content is a tautology.

Sources:
- [Preon (Wikipedia)](https://en.wikipedia.org/wiki/Preon)
- [Rishon model (Wikipedia)](https://EN.wikipedia.com/wiki/Rishon_model)
- [arXiv hep-ph/9709227](https://arxiv.org/pdf/hep-ph/9709227v1)
- [Harari–Shupe preon model and phase space, arXiv:0803.0223](https://arxiv.org/pdf/0803.0223)
