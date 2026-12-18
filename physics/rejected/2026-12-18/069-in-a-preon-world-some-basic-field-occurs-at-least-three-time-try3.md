# In a preon world, some basic field occurs at least three times across the quarks and leptons

- Hypothesis: #69 Quarks and electrons are composite ([file](../../hypotheses/069-quarks-and-electrons-are-composite.md), [Lean](../../formal/H069.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [069-in-a-preon-world-some-basic-field-occurs-at-least-three-time-try3.lean](069-in-a-preon-world-some-basic-field-occurs-at-least-three-time-try3.lean)

## Result
Count every constituent of all twelve quarks and leptons, counting repeats. If the hypothesis holds, at least one basic species appears three or more times in that count. A preon spectrum therefore cannot use each building block only once or twice. At least one preon must be a building block shared across the spectrum, as T̄ and V̄ are in the rishon model.

## How it follows from the hypothesis
1. Let S be the set of basic species that actually occur. For each fermion f, every species in its content lies in S. So the number of constituents of f equals the sum over b in S of the number of copies of b in f (lemma `card_eq_sum_count`).
2. Every fermion has at least 2 constituents (first conjunct). Summing over the 12 fermions gives a total of at least 24 constituents.
3. Swap the order of summation. The same total equals the sum over b in S of the number of times b occurs across all fermions.
4. Suppose every species occurs at most twice in total. Then the total is at most 2·|S|.
5. There are fewer species than fermions (second conjunct), so |S| ≤ 11 and the total is at most 22. That contradicts step 2, so some species occurs at least 3 times.

## Why the hypothesis is needed
In the Standard-Model-like `elementaryWorld`, each fermion is its own basic field. Every species then occurs exactly once in total, so the Result fails.

Both conjuncts are used:
- **Two or more constituents alone is not enough.** Give each fermion two basic fields of its own. Then there are 24 species and each occurs once.
- **Fewer species alone is not enough.** Take 11 elementary species, with one of them used for two fermions. The largest occurrence count is then 2.

The bound comes only from combining "at least two constituents each" with "fewer than twelve species", since 24 > 2·11.

```lean
/-- Total number of times basic species `b` occurs, counted with multiplicity,
in the constituent content of all twelve quarks and leptons. -/
def totalOccurrences (w : World) (b : Fin w.nBasic) : ℕ :=
  ∑ f : Fermion, (w.content f).count b

/-- Some basic field is used at least three times across the whole fermion spectrum. -/
def Result (w : World) : Prop :=
  ∃ b : Fin w.nBasic, 3 ≤ ∑ f : Fermion, (w.content f).count b
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match:** The Result says some basic species occurs at least 3 times, counted with multiplicity, across the 12 fermions. The English says the same thing. The mention of T̄ and V̄ in the rishon model is only an illustration and claims nothing extra.
- **Not from the wild part:** The proof is plain pigeonhole counting. At least 2 constituents for each of 12 fermions gives at least 24 constituents, spread over at most 11 species, and 24 > 2·11. Nothing about compositeness as physics is used: no binding, no compositeness scale, no generations as excitations. Charge additivity, masses, radii and `pointlike_iff` play no part. The hypothesis supplies only the two numbers (≥2 and <12), and the conclusion is the immediate arithmetic consequence of those numbers.
- **Not worth keeping:** The conclusion is also physically empty. Any economical preon model obviously reuses its preons; that is the point of having fewer building blocks. Real models do far more: the rishon model builds all 12 states from 2 preons and their antiparticles. The bound is so weak that it says nothing about the 7 TeV contact-interaction limits or any other observable.
- **Novelty:** Reusing a small set of preons is the founding "economy" idea of preon models (Harari–Shupe rishons, haplons). I found no paper that states this exact bound, but it is a trivial pigeonhole consequence of the definitions, so it counts as known in substance.
- **Search:** one search on "preon models economy fewer preons than quarks and leptons… counting argument". Results:
  - [Preon (Wikipedia)](https://EN.wikipedia.com/wiki/Preon)
  - [hep-ph/0309213 "Preon Prophecies by the Standard Model"](https://arxiv.org/pdf/hep-ph/0309213)
  - [hep-ph/9709227](https://arxiv.org/pdf/hep-ph/9709227v2)
  - [hep-ph/9802339](https://ar5iv.labs.arxiv.org/html/hep-ph/9802339)
  - [arXiv:1302.2118](https://export.arxiv.org/pdf/1302.2118)
  - [hep-ph/9904493](https://arxiv.org/pdf/hep-ph/9904493)
