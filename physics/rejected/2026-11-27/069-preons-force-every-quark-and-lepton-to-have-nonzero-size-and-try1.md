# Preons force every quark and lepton to have nonzero size, and some two of them to share a constituent species

- Hypothesis: #69 Quarks and electrons are composite ([file](../../hypotheses/069-quarks-and-electrons-are-composite.md), [Lean](../../formal/H069.lean))
- Date: 2026-11-27
- Status: REJECTED
- Lean: [069-preons-force-every-quark-and-lepton-to-have-nonzero-size-and-try1.lean](069-preons-force-every-quark-and-lepton-to-have-nonzero-size-and-try1.lean)

## Result
In any world where the preon hypothesis holds, two things are true:

1. **Every quark and lepton has nonzero size.** Its radius, which stands for the inverse compositeness scale, is strictly positive in all 12 cases, across all three generations. No observed fermion is pointlike.
2. **Some constituent is shared.** There are two different observed fermions that both contain at least one basic constituent of the same species. They could be two quarks, a quark and a lepton, or the same type in two generations. In other words, the 12 quark and lepton species cannot each be built from their own private set of constituents.

Together, these say that compositeness is universal and that the species share building blocks.

## How it follows from the hypothesis
1. Take any fermion `f`. The hypothesis says `f` has at least 2 constituents, so its constituent count is not 1. The modelling rule `pointlike_iff` says `f` has radius 0 exactly when the count is 1. So its radius is not 0, and since radii are never negative, the radius is strictly positive.
2. Every fermion's content is non-empty, so for each `f` we can pick one constituent species `b(f)` from it.
3. Each picked `b(f)` is in `constituentsUsed`, the set of basic species actually used to build fermions. So `b` is a map from the 12 fermions into that set.
4. The hypothesis says this set has fewer than 12 elements. By the pigeonhole principle (`Fintype.exists_ne_map_eq_of_card_lt`), there are two different fermions `x ≠ y` with `b(x) = b(y)`.
5. That species appears in the content of both `x` and `y`, which is the second part of the Result.

## Why the hypothesis is needed
In the Standard-Model-like `elementaryWorld`, every quark and lepton is its own single basic field with radius 0. The first part of the Result already fails there, so `needs` holds. That world satisfies every modelling assumption. Only the preon claim (bound states of at least two constituents, built from fewer species) rules it out.

```lean
def Result (w : World) : Prop :=
  (∀ f : Fermion, 0 < w.radius f) ∧
  ∃ f f' : Fermion, f ≠ f' ∧ ∃ b, b ∈ w.content f ∧ b ∈ w.content f'
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English says the same thing as `Result`. Part 1: every one of the 12 fermions has radius > 0. Part 2: two different fermions share at least one constituent species. "Cannot each be built from their own private set" is just the negation of "all disjoint", which is the same claim. The English doesn't claim anything extra in substance. "Compositeness is universal" is only a paraphrase of part 1.
- **FROM_WILD is NO** because the Result just restates the hypothesis using the definitions. Nothing physical is being derived.
  - Part 1 comes entirely from the modelling rule `pointlike_iff`, which the authors wrote into `World` so that "radius = 0 ⇔ exactly 1 constituent." Combined with "≥ 2 constituents" in the hypothesis and `radius_nonneg`, it is a one-line rewrite. The "nonzero size" isn't a consequence of compositeness. It was built into the model as an axiom. In real physics, a composite state's size is ~1/Λ, and that's how compositeness is defined, not something derived from it.
  - Part 2 is the pigeonhole principle applied to the second clause of the hypothesis: fewer than 12 species used, 12 fermions, each fermion has nonempty content. That is plain finite combinatorics, and it restates "fewer, more basic particles" almost word for word.
  - The hypothesis is used only through its two literal clauses, each fed into a trivial lemma. None of the physics content (binding dynamics, generations as excitations, the experimental scale Λ ≳ 7 TeV) plays any part. `mass` is never used.
- **NOVELTY is KNOWN.** Two points are standard in the preon literature:
  - "Composite ⇒ finite size ~ 1/Λ" is the very definition behind compositeness searches through contact interactions.
  - Preons being shared across quarks and leptons is the whole point of minimal preon models. The rishon model builds every quark and lepton from just T and V. That model is the witness used in `sat` here.
  - Search run: "preon model composite quarks leptons finite size compositeness scale shared constituents rishon". It found the rishon model (two constituents, all fermions are three-rishon triplets, heavier generations taken to be "excitations") and preon reviews. Nothing more was needed, because the Result is a definitional triviality.
- **Verdict:** not worth keeping. The Lean proof is valid, but the Result is a definitional restatement plus pigeonhole and adds no physics.

Sources:
- [Rishon model (Wikipedia)](https://en.wikipedia.org/wiki/Rishon_model)
- [hep-ph/9904493](https://arxiv.org/pdf/hep-ph/9904493)
- [hep-ph/9909569](https://arxiv.org/pdf/hep-ph/9909569)
- [A topological model of composite preons, hep-ph/0503213](https://arxiv.org/pdf/hep-ph/0503213)
- [Supersymmetric Extension of Preonic Models, 1708.01811](https://arxiv.org/pdf/1708.01811)
- [Higgs Pain? Take a Preon!, hep-ph/9709227](https://arxiv.org/pdf/hep-ph/9709227)
- [hep-ph/0208135](https://ar5iv.labs.arxiv.org/html/hep-ph/0208135)
