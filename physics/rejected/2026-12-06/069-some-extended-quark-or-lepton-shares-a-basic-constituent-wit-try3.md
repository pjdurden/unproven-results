# Some extended quark or lepton shares a basic constituent with a different quark or lepton

- Hypothesis: #69 Quarks and electrons are composite ([file](../../hypotheses/069-quarks-and-electrons-are-composite.md), [Lean](../../formal/H069.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [069-some-extended-quark-or-lepton-shares-a-basic-constituent-wit-try3.lean](069-some-extended-quark-or-lepton-shares-a-basic-constituent-wit-try3.lean)

## Result
In any world satisfying the preon hypothesis, there are two distinct observed fermions f ≠ f' (quarks or leptons, of any generation) that both have strictly positive spatial size and that contain a common basic constituent b. So under this hypothesis, flavours cannot each be built from their own private set of constituents. At least one basic field sits inside two different particles that both have finite size. Physically, one preon-level interaction of b therefore acts on two different observed flavours through their form factors. This is the structure that contact-interaction searches probe.

## How it follows from the hypothesis
1. **Finite size.** By the bound-state clause, every fermion has at least 2 constituents. The model says radius = 0 exactly when there is 1 constituent, and radius ≥ 0. So every fermion has positive radius.
2. **Pick one constituent per fermion.** Each constituent multiset is nonempty, so choose a constituent g(f) ∈ content f for each fermion f.
3. **All choices land among the used species.** Each g(f) is one of the basic species actually used, `constituentsUsed w`.
4. **Pigeonhole.** The "fewer, more basic" clause says fewer than 12 species are used, but there are 12 fermions. So g maps 12 fermions into fewer than 12 species. Two distinct fermions x ≠ y must have g(x) = g(y) = b.
5. **Conclusion.** b lies in both content x and content y, and both have positive radius by step 1.

## Why the hypothesis is needed
- **Standard-Model world:** every fermion is its own pointlike basic field. All radii are 0 and no two fermions share a constituent, so the Result fails (`needs`).
- **"Fewer species" clause:** without it the Result also fails. A world with 24 basic species, where each fermion is a bound state of two private species, has all radii positive but no shared constituent. The pigeonhole step comes from the hypothesis's "fewer, more basic particles" content.
- **Bound-state clause:** this clause gives the positive sizes. A world where two up-type generations are the same single pointlike species, and everything else is elementary, has a shared constituent but radius 0.

```lean
/-- Two distinct quarks/leptons, both of nonzero spatial size, contain a common basic
constituent. -/
def Result (w : World) : Prop :=
  ∃ f f' : Fermion, f ≠ f' ∧ 0 < w.radius f ∧ 0 < w.radius f' ∧
    ∃ b, b ∈ w.content f ∧ b ∈ w.content f'
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The one-line claim ("some extended quark or lepton shares a basic constituent with a different one") does match `Result`. The longer English text says more than `Result` does. It says one preon-level interaction of b "acts on two different observed flavours through their form factors" and that this is "the structure that contact-interaction searches probe." The Lean model has no interactions, form factors or contact operators, so those statements are not part of `Result`. Because of this extra physics, I answer NO.
- **FROM_WILD.** The proof is just the pigeonhole principle: 12 fermions mapped into fewer than 12 used species. Positive radius follows from the ≥2-constituent clause plus the modelling axiom `pointlike_iff`, which simply defines "extended" to mean "has more than one constituent." The clause that does the work is "built from fewer species than there are fermions." Saying that the constituents must then be shared just repeats that clause; it is not a consequence of the physics of compositeness. The physically wild part, which is real substructure that experiment could see (a contact scale, excited fermions, generations as excitations), plays no role. The `radius` and `mass` fields are labels; mass is never used. The result follows from counting and from how the model is defined, not from anything about preons.
- **NOVELTY.** Shared constituents are the whole point of every economical preon model. The rishon model (Harari–Shupe) builds all of the 1st-generation quarks and leptons, and their antiparticles, from 2 rishons and their antiparticles. Haplon, trion and similar models do the same. The fact that "fewer constituents than flavours" means some flavours share constituents is known and has no content beyond counting.
- **Search:** "preon models fewer constituents than quarks and leptons shared constituents economy rishon" (one search). Sources: [Rishon model (Wikipedia)](https://en.wikipedia.org/wiki/Rishon_model), [Preon (Wikipedia)](https://EN.wikipedia.com/wiki/Preon), [Harari–Shupe model and phase space, arXiv:0803.0223](https://arxiv.org/pdf/0803.0223), [arXiv:hep-ph/9904493](https://arxiv.org/pdf/hep-ph/9904493), [Supersymmetric preonic models, arXiv:1708.01811](https://arxiv.org/pdf/1708.01811).
- **Verdict:** Not worth keeping. It is a pigeonhole argument dressed up as physics, and the English adds interaction claims that the Lean statement does not contain.
