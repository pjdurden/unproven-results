# Preon compositeness forces every quark and lepton to have nonzero size and two of them to share a constituent

- Hypothesis: #69 Quarks and electrons are composite ([file](../../hypotheses/069-quarks-and-electrons-are-composite.md), [Lean](../../formal/H069.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [069-preon-compositeness-forces-every-quark-and-lepton-to-have-no-try1.lean](069-preon-compositeness-forces-every-quark-and-lepton-to-have-no-try1.lean)

## Result
In any World satisfying the hypothesis, two things hold:
1. No quark or lepton is pointlike: each has strictly positive radius, so a finite compositeness scale exists for every one of the 12 species.
2. Some two different quarks or leptons contain at least one basic field of the same species.

This rules out every way of building each observed fermion from its own separate set of fields. That holds even though the hypothesis says nothing about pairs of fermions.

## How it follows from the hypothesis
1. Take any fermion f. Its radius is nonnegative, so either it is positive or it equals 0.
2. If the radius were 0, the `pointlike_iff` assumption would make f a single basic field (card = 1). The hypothesis says f has at least 2 constituents, so this is impossible and the radius is positive.
3. Every fermion's content is nonempty, so we can choose one constituent `pick f` from each fermion f.
4. Each chosen constituent is one of the basic species actually used, so `pick` maps all 12 fermions into `constituentsUsed w`.
5. The hypothesis says `constituentsUsed w` has fewer than 12 elements. By the pigeonhole principle, two distinct fermions x ≠ y have `pick x = pick y`. That basic species lies in the content of both.

## Why the hypothesis is needed
The Standard-Model-like `elementaryWorld` satisfies every modelling assumption, but each fermion there is its own pointlike basic field with radius 0, so the Result fails. In that world the 12 fermions also share no constituents at all. The Result rests on both parts of the hypothesis: having at least two constituents gives the nonzero size, and having fewer species than fermions gives the sharing.

```lean
/-- Every quark and lepton has positive spatial size, and some two distinct quarks/leptons
share a common basic constituent species. -/
def Result (w : World) : Prop :=
  (∀ f : Fermion, 0 < w.radius f) ∧
  ∃ f g : Fermion, f ≠ g ∧ ∃ b : Fin w.nBasic, b ∈ w.content f ∧ b ∈ w.content g
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches Result: every fermion has positive radius, and two distinct fermions share a basic species. "A finite compositeness scale for each species" is a gloss on the comment that radius ≈ 1/Λ, and it adds no mathematical content. "Rules out building each fermion from its own separate set of fields" is just the negation of part 2. One rhetorical overstatement: saying the result holds "even though the hypothesis says nothing about pairs of fermions" is false, because the species-count clause is a global statement about all 12 fermions together.
- **Not from the wild part (both conjuncts are trivial).**
  - Part 1: the model itself puts in `pointlike_iff` (radius = 0 ↔ exactly one constituent). Requiring at least 2 constituents then gives radius ≠ 0 directly, and `radius_nonneg` makes it positive. That is unpacking definitions. The physical content (bound states have finite size) was assumed in the modelling axiom, not derived from the preon hypothesis.
  - Part 2: this is the pigeonhole principle. Hypothesis clause 2 says fewer than 12 species are used, so 12 fermions with nonempty content must share one. That is known mathematics applied to a restated hypothesis. It also needs only clause 2, so the "wild" bound-state part plays no role here.
  - The result is essentially the hypothesis read back through the definitions. Its two conjuncts each follow from one clause by a one-step argument.
- **Known.** Preon models are defined as having fewer fundamental particles than the Standard Model, so shared constituents follow by construction; Harari–Shupe rishons, for example, build every fermion from T and V. That compositeness means finite size, set by a compositeness scale Λ (bounded at a few TeV or more), is textbook. Searched "preon model fewer constituents than quarks leptons shared constituents compositeness scale finite size". Sources: https://en.wikipedia.org/wiki/Preon ; https://arxiv.org/pdf/hep-ph/9909569 ; https://arxiv.org/pdf/hep-ph/9709227v2 ; https://arxiv.org/pdf/2608.00166
- **Verdict: discard.** The result is a definitional tautology plus pigeonhole, with no new physics content.
