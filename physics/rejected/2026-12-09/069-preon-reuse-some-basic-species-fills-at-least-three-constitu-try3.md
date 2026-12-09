# Preon reuse: some basic species fills at least three constituent slots among the quarks and leptons

- Hypothesis: #69 Quarks and electrons are composite ([file](../../hypotheses/069-quarks-and-electrons-are-composite.md), [Lean](../../formal/H069.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [069-preon-reuse-some-basic-species-fills-at-least-three-constitu-try3.lean](069-preon-reuse-some-basic-species-fills-at-least-three-constitu-try3.lean)

## Result
For each basic species b, let N_b be the number of times b appears as a constituent across all twelve observed fermions (3 generations × up quark, down quark, charged lepton, neutrino), counting repeats. If the preon hypothesis holds, then N_b ≥ 3 for at least one species. So at least one preon species must be used three or more times across the fermion spectrum.

Without compositeness this can fail. In the Standard Model picture every species occurs exactly once, so N_b = 1. It also fails in a world with few species but no compositeness. Take 11 pointlike species where two fermions are the same single field. Then N_b ≤ 2 for every b. So the "fewer species" clause alone does not give the result. The "at least two constituents" clause is what drives it.

## How it follows from the hypothesis
1. Let S be the set of basic species actually used (`constituentsUsed`). Every constituent of a fermion f is in S. So the number of constituents of f equals the sum over b in S of how many times b appears in f (`card_eq_sum_used`).
2. Sum this over all 12 fermions and swap the order of summation. The total number of constituent slots, Σ_f |content f|, equals Σ_{b∈S} N_b.
3. Compositeness says each fermion has at least 2 constituents. So there are at least 12 · 2 = 24 slots.
4. Suppose instead that N_b ≤ 2 for every species. Then Σ_{b∈S} N_b ≤ 2|S|.
5. "Fewer species" says |S| < 12, so 2|S| ≤ 22 < 24. This is a contradiction, so some species has N_b ≥ 3.

## Why the hypothesis is needed
In `elementaryWorld` every quark and lepton is its own pointlike basic field. Each species appears in exactly one fermion, exactly once, so N_b = 1 < 3 for every b (`needs`).

The proof uses both parts of the hypothesis. Compositeness gives at least 24 slots. The species bound means that species with N_b ≤ 2 can fill at most 22 of them. Neither part is enough alone:
- With 11 pointlike species, the largest N_b is 2.
- If each fermion is built from 2 species of its own (24 species in total), the largest N_b is 1.

```lean
/-- Total number of times basic species `b` occurs as a constituent, counted with
multiplicity, across all twelve observed quarks and leptons. -/
def totalCount (w : World) (b : Fin w.nBasic) : ℕ :=
  ∑ f : Fermion, (w.content f).count b

/-- Some single basic species fills at least three constituent slots in the
quark/lepton spectrum. -/
def Result (w : World) : Prop :=
  ∃ b : Fin w.nBasic, 3 ≤ totalCount w b
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** In Lean, `Result` says ∃ b, 3 ≤ Σ_f count_b(content f). That is the same as the English "some species fills ≥3 constituent slots, counting repeats." The extra examples in the English (11 pointlike species, 24 private species, the Standard Model with N_b = 1) only explain why the hypothesis is needed. They don't add anything to the claim, so they don't inflate it.
- **FROM_WILD.** The result is just the pigeonhole principle applied to the two clauses of `Hypothesis`, written as numbers. Clause 1 gives Σ_f |content f| ≥ 24 slots. Clause 2 gives |S| ≤ 11 species. So 24 slots go into at most 11 boxes, and some box gets ≥ ⌈24/11⌉ = 3. No physics enters at any point: not the charges (`charge_add`), not mass or radius, not the generation structure. Both clauses are needed, but only as two inequalities to combine, so this is a restatement of the hypothesis's arithmetic and not a consequence of compositeness.
- **The result is also very weak.** Any real preon model reuses constituents much more than this. In the rishon witness each species appears dozens of times. The generation-excitation idea alone makes any reused content count 3 times. The bound 3 is just ⌈24/11⌉ and says nothing about preon dynamics. The physics content amounts to "fewer building blocks means they get reused," which is the whole point of preon models in the first place.
- **NOVELTY.** "Fewer constituents, reused across the fermions" is the stated economy idea behind preon and rishon models. Harari–Shupe build one generation from 2 rishons plus their antiparticles. Salam–Pati use a small set of somon, flavon and chromon types. The counting step is an exercise-level pigeonhole argument. I found no paper that states this exact bound, but it adds nothing to the literature.
- **Searches:** "preon models economy fewer constituents… rishon counting". [Preon (Wikipedia)](https://en.wikipedia.org/wiki/Preon), [Rishon model (Wikipedia)](https://en.wikipedia.org/wiki/Rishon_model), [hep-ph/9904493](https://arxiv.org/pdf/hep-ph/9904493), [arXiv:0803.0223 (Harari–Shupe model)](https://arxiv.org/pdf/0803.0223).
- **Verdict:** don't keep.
