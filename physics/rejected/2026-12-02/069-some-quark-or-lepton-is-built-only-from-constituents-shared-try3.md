# Some quark or lepton is built only from constituents shared with other quarks or leptons

- Hypothesis: #69 Quarks and electrons are composite ([file](../../hypotheses/069-quarks-and-electrons-are-composite.md), [Lean](../../formal/H069.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [069-some-quark-or-lepton-is-built-only-from-constituents-shared-try3.lean](069-some-quark-or-lepton-is-built-only-from-constituents-shared-try3.lean)

## Result

If the preon hypothesis holds, at least one of the 12 observed quarks and leptons has no private constituent. Every basic field inside it also appears inside some other quark or lepton. So a preon world cannot give each observed fermion its own "label" constituent that sets it apart from the rest. At least one fermion is made entirely of building blocks it shares with other fermions.

## How it follows from the hypothesis

1. Assume the result fails. Then every fermion `f` has a private constituent `p f`: a basic field that occurs in `f` and in no other fermion. Choosing one for each fermion gives a map `p : Fermion → Fin nBasic`.
2. The map `p` is injective. Suppose `p f = p f'` with `f ≠ f'`. Since `p f'` occurs in `f'`, so does `p f`. That contradicts `p f` being private to `f`.
3. Each `p f` is a constituent that is actually used, so the image of `p` lies inside `constituentsUsed w`.
4. Since `p` is injective, `12 = card Fermion ≤ card (constituentsUsed w)`.
5. The preon clause "fewer basic species than quark and lepton species" says `card (constituentsUsed w) < 12`. This contradicts step 4, so some fermion has no private constituent.

## Why the hypothesis is needed

The argument relies on the central preon idea: there are fewer basic species than observed fermions. The bound-state clause by itself is not enough. In the Standard-Model-like `elementaryWorld`, each fermion is its own single basic field and no two fermions share anything. So every fermion's only constituent is private, and the Result fails there (`needs`). With 12 or more basic species, every fermion can have a private tag, for example by adding a constituent of its own to each fermion. The counting step works only under the "fewer, more basic particles" clause.

```lean
/-- Some quark or lepton has no private constituent: each basic field inside it also
occurs inside some other quark or lepton. -/
def Result (w : World) : Prop :=
  ∃ f : Fermion, ∀ b ∈ w.content f, ∃ g : Fermion, g ≠ f ∧ b ∈ w.content g
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: I don't think this is worth keeping.

**MATCH.** The English says what `Result` says: some fermion has every constituent also occurring in another fermion. The "no private label constituent" wording means the same thing. The proof sketch and the "why the hypothesis is needed" section don't claim more than that.

**FROM_WILD.** This is a NO.
- `Result` is the pigeonhole principle applied to the counting clause, `card constituentsUsed < 12`. If every one of the 12 fermions had a private constituent, the map from fermions to those constituents would be one-to-one, so at least 12 species would be in use. That contradicts the clause.
- The wild part of the hypothesis is the compositeness clause: every fermion has ≥2 constituents and has insides. The proof never uses it. The submission's own "Why the hypothesis is needed" section says the bound-state clause alone is not enough.
- None of the physics is used either: charge additivity, `radius`/`pointlike_iff` and masses play no part. Any 12 objects labelled by fewer than 12 tags give the same result, whatever the tags are.
- So this is a direct restatement of the "fewer species" clause, plus basic combinatorics. It says nothing new about compositeness, preon dynamics, generations or the contact-scale limits.
- It's also physically empty. Constituents shared across fermions are the whole point of the preon idea. In the rishon model, 2 rishon types and their antiparticles build every quark and lepton, so every constituent is shared by construction.

**NOVELTY.** Preon models are defined as using fewer fundamental particles than the Standard Model, so some constituents have to be shared. Harari–Shupe build all quarks and leptons from T and V plus their antiparticles. Fritzsch–Mandelbaum's haplon model uses four preons for the light family. The pigeonhole consequence is known, and too obvious for anyone to state as a result. Search: "preon models fewer constituents than quarks and leptons shared constituents rishon economy".

Sources:
- [Preon (Wikipedia)](https://en.wikipedia.org/wiki/Preon)
- [Rishon model (Wikipedia)](https://EN.wikipedia.com/wiki/Rishon_model)
- [hep-ph/9709227](https://arxiv.org/pdf/hep-ph/9709227v1)
- [Harari–Shupe preon model and phase space, arXiv:0803.0223](https://arxiv.org/pdf/0803.0223)
