# Fewer basic species force two different quarks or leptons to share a constituent

- Hypothesis: #69 Quarks and electrons are composite ([file](../../hypotheses/069-quarks-and-electrons-are-composite.md), [Lean](../../formal/H069.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [069-fewer-basic-species-force-two-different-quarks-or-leptons-to-try3.lean](069-fewer-basic-species-force-two-different-quarks-or-leptons-to-try3.lean)

## Result

In any preon world, at least two different observed fermions (quarks or leptons, from any generation) contain the same species of basic constituent. So at least one pair of observed particles has an internal building block in common. In a composite model that shared preon gives a direct link between the two particles, through constituent exchange or contact interactions. When every fermion is elementary, no such link can exist.

## How it follows from the hypothesis

1. Every fermion's constituent content is nonempty (`content_ne`). So for each of the 12 fermions f we can pick one basic species `pick f` that occurs in it.
2. Each picked species is one of the species actually used, so it lies in `constituentsUsed w`. This gives a map from the 12 fermions into the set of used species.
3. Assume, for contradiction, that no two different fermions share a basic species. If `pick f = pick f'`, then `pick f` lies in both `content f` and `content f'`, and this forces f = f'. So the map is injective.
4. An injective map from the fermions into the used species means there are at least as many used species as fermions: 12 ≤ |constituentsUsed w|.
5. The preon hypothesis says there are fewer basic species than quark and lepton species (`|constituentsUsed w| < 12`). That contradicts step 4, so two different fermions share a constituent.

## Why the hypothesis is needed

In the Standard-Model-like `elementaryWorld`, each fermion is its own basic field, and different fermions are different fields. No two of them share anything, so the Result fails. The part of the hypothesis doing the work is the preon claim that there are *fewer* basic species. The "at least two constituents" part alone is not enough. Consider a world where each of the 12 fermions is a bound state of 2 private constituents, giving 24 species. It satisfies that part, and still no two fermions share anything.

```lean
/-- Constituent sharing: two different observed quarks/leptons contain a common basic
species of constituent. -/
def Result (w : World) : Prop :=
  ∃ f g : Fermion, f ≠ g ∧ ∃ b, b ∈ w.content f ∧ b ∈ w.content g
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The headline sentence ("at least two different observed fermions contain the same species of basic constituent") matches `Result` exactly. The English then claims more than that. It says the shared preon "gives a direct link between the two particles, through constituent exchange or contact interactions." It also says "when every fermion is elementary, no such link can exist." Neither is in `Result`, which only says a shared element exists in two multisets. Nothing about interactions, exchange or contact terms is modelled. The elementaryWorld counterexample shows only that `Result` fails in that one world. It does not show that "no link can exist" in elementary theories in general. So the English overclaims.
- **FROM_WILD:** `Result` is the pigeonhole principle applied to the second half of the hypothesis. That half says fewer than 12 used species, and `content_ne` says every content is nonempty. The physically wild part is "every quark and lepton is a bound state of at least 2 constituents," and the proof never uses it. The write-up admits this. Also, "fewer used species than fermion species" is just the counting form of "some species is reused." So the hypothesis clause and `Result` say nearly the same thing: one is "the map from fermions to species is not injective," the other is "some fixed species falls into two fermions." The conclusion is a restatement plus known finite combinatorics. It does not depend on anything about compositeness. A world where 12 fermions are each a single field drawn from 11 species would satisfy the counting clause and `Result` without anything being composite. Only `pointlike_iff` and the ≥2 clause would object, and the proof uses neither.
- **NOVELTY:** The idea that quarks and leptons share common preons is the starting premise of preon models, not a consequence. Rishon models build u, d, e and ν from 2 rishons plus their antiparticles. Shared constituents are cited as the explanation for the quark–lepton charge relation and anomaly cancellation. The pigeonhole step itself is textbook mathematics. Search: "preon model fewer preons than quarks leptons share constituents rishon economy". Sources: [hep-ph/9909569](https://arxiv.org/pdf/hep-ph/9909569), [hep-ph/9709227](https://arxiv.org/pdf/hep-ph/9709227v1), [hep-ph/0208135](https://ar5iv.labs.arxiv.org/html/hep-ph/0208135), [hep-ph/9802339](https://ar5iv.labs.arxiv.org/html/hep-ph/9802339), [hep-ph/9904493](https://arxiv.org/pdf/hep-ph/9904493).
- **Verdict:** Not worth keeping. It is a pigeonhole restatement of the encoding of "fewer," the composite part of the hypothesis does no work, and the English claims more than `Result` says.
