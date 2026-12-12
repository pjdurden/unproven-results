# Composite quarks and leptons force some preon to be used at least three times

- Hypothesis: #69 Quarks and electrons are composite ([file](../../hypotheses/069-quarks-and-electrons-are-composite.md), [Lean](../../formal/H069.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [069-composite-quarks-and-leptons-force-some-preon-to-be-used-at-try1.lean](069-composite-quarks-and-leptons-force-some-preon-to-be-used-at-try1.lean)

## Result
Suppose every quark and lepton is a bound state of at least two constituents, and all of them are built from fewer basic species than the 12 observed quark and lepton species. Then some single basic species appears at least three times in total, counted with multiplicity, across the constituent contents of the 12 fermions.

For example, in the rishon model the T rishon appears 6 times: twice in u, in each of the 3 generations.

## How it follows from the hypothesis
1. Suppose the result fails. Then every basic species `b` occurs at most twice in total: `occurrences w b ≤ 2`.
2. A species that no fermion uses has zero occurrences. So the sum of occurrences over all species equals the sum over the species actually used.
3. For any multiset over `Fin n`, its size is the sum of the counts of all elements (`card_eq_sum_count`). Sum this over the 12 fermions and swap the order of summation. The total number of constituent slots then equals the sum of occurrences over all species.
4. Every fermion has at least 2 constituents, so there are at least 12 · 2 = 24 slots.
5. By steps 1 and 2, the total is at most 2 · (number of species used). That number is at most 11, so the total is at most 22. This contradicts step 4 (`omega`).

## Why the hypothesis is needed
In the Standard-Model-like `elementaryWorld`, each of the 12 basic fields is exactly one fermion. Every species then occurs exactly once, so the result fails (`needs`).

Each half of the hypothesis is needed on its own:
* With only the "fewer species" condition (single constituents, 11 species), there are 12 slots. That only forces some species to appear twice.
* With only the "at least two constituents" condition (12 species), there are 24 slots. These can be spread evenly as 2 per species.

The two conditions together push the count past the pigeonhole threshold, since 24 > 2 · 11.

```lean
/-- Total number of times basic species `b` appears, with multiplicity, in the constituent
content of all twelve quarks and leptons. -/
def occurrences (w : World) (b : Fin w.nBasic) : ℕ :=
  ∑ f : Fermion, Multiset.count b (w.content f)

/-- Some basic species is used at least three times across the quark/lepton spectrum. -/
def Result (w : World) : Prop :=
  ∃ b : Fin w.nBasic, 3 ≤ occurrences w b
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim says the same thing as `Result`: some basic species appears at least 3 times, counted with multiplicity, across all 12 fermion contents. The rishon example is correct (T appears twice in u, across 3 generations, so 6 times). The English adds nothing beyond `Result`.
- **FROM_WILD: no.** The proof does use both halves of `Hypothesis`, and both halves are needed. But the result is just the pigeonhole principle applied to how the hypothesis is written down. There are 12 fermions with at least 2 constituents each, so at least 24 slots. There are at most 11 species. Since 24 > 2·11, some species fills 3 slots. No physics goes in: charge additivity, masses, radius and `pointlike_iff` are never used. The "fewer than 12 species" condition is also the modeller's own reading of "fewer, more basic particles", so the result restates the definition as arithmetic. It also says nothing about the physical claim that the three generations are excitations of one set of constituents. In any real preon model (rishon, haplon, Preon Trinity), each preon is reused many times anyway, so "≥3" is far weaker than what any concrete model already shows. No experiment could check it, and it says nothing about compositeness scales or the >7 TeV contact-interaction bound.
- **NOVELTY: known.** This is the pigeonhole principle, which is standard mathematics. Preon papers make the same and stronger counting points: few preons reused across all fermions, and the claim that a 6+6 fermion model needs at least 5 preons (Preon Trinity, hep-ph/9909569). Search: "preon model counting constituents pigeonhole fewer preon species…". No source states this exact ≥3 bound, because it is too trivial for anyone to write down.
- **Verdict:** don't keep it. It's a correct but empty counting fact that follows from the definition.

Sources:
- [Preon (Wikipedia)](https://EN.wikipedia.com/wiki/Preon)
- [Preon Trinity, hep-ph/9802339](https://arxiv.org/pdf/hep-ph/9802339)
- [hep-ph/9909569](https://arxiv.org/pdf/hep-ph/9909569)
- [Preon Trinity – Schematic Model, hep-ph/0208135](https://arxiv.org/pdf/hep-ph/0208135)
- [hep-ph/9709227](https://arxiv.org/pdf/hep-ph/9709227v1)
