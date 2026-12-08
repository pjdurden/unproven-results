# Some spatially extended quark or lepton has no constituent of its own

- Hypothesis: #69 Quarks and electrons are composite ([file](../../hypotheses/069-quarks-and-electrons-are-composite.md), [Lean](../../formal/H069.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [069-some-spatially-extended-quark-or-lepton-has-no-constituent-o-try3.lean](069-some-spatially-extended-quark-or-lepton-has-no-constituent-o-try3.lean)

## Result
If the preon hypothesis holds, then at least one quark or lepton has positive size and has no constituent that belongs only to it. Every basic field inside it also appears inside some other quark or lepton. So no dedicated "label" preon carries that fermion's identity. Its identity has to come from how shared preons are combined: their multiplicities and their arrangement.

## How it follows from the hypothesis
1. Being composite means having size. Each fermion has at least 2 constituents, so its content does not have cardinality 1. By `pointlike_iff` its radius is not 0. Since `radius_nonneg` holds, the radius is strictly positive, so every fermion is extended.
2. Suppose the conclusion fails. Then, by step 1, every fermion `f` has a private constituent `p f`. This is a basic species in `f` that appears in no other fermion.
3. The map `p` is injective. Suppose `p f = p f'` with `f ≠ f'`. Then `p f` lies in `f'`, because `p f'` does. That contradicts the privacy of `p f`.
4. The image of `p` lies inside the set of species actually used, so 12 = |Fermion| ≤ |constituentsUsed|.
5. The second half of the hypothesis says fewer than 12 basic species are used. This contradicts step 4. So some extended fermion has no private constituent.

## Why the hypothesis is needed
Compositeness alone does not give this result. In `pairWorld`, each of the 12 fermions is a bound state of two copies of its own private species, and each copy carries half the fermion's charge. Every fermion is composite and extended, but every constituent is private, so `Result` fails. The conclusion comes from the "fewer, more basic particles" half of the hypothesis, through the pigeonhole argument in steps 3 and 4. The compositeness half is what makes the fermion it finds spatially extended. `Result` also fails in the Standard-Model-like `elementaryWorld`, where every fermion is pointlike.

```lean
/-- Some spatially extended quark or lepton is built entirely from basic species that
also occur in other quarks or leptons: it has no constituent of its own. -/
def Result (w : World) : Prop :=
  ∃ f : Fermion, 0 < w.radius f ∧
    ∀ b ∈ w.content f, ∃ f' : Fermion, f' ≠ f ∧ b ∈ w.content f'
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English headline says some extended fermion has no constituent of its own. That is exactly what `Result` says: there is an f with radius > 0 where every constituent b of f also appears in some other f' ≠ f. One part of the prose goes too far, though. "Its identity has to come from … their arrangement" is not in the formal statement, and `World` has no notion of arrangement at all. Only multisets are modelled. That line is commentary, not part of the claim, so I count the match as YES.
- **FROM_WILD.** The answer is NO, because the proof is just the pigeonhole principle applied to the clause that was written into `Hypothesis`. That clause says the number of species used is less than 12. The result: 12 fermions can't each have a private species when there are fewer than 12 species. That is close to a restatement of "fewer basic particles than fermions," not a consequence of the physical idea of compositeness.
  - The other half of the result, radius > 0, comes straight from the modelling assumptions `pointlike_iff` and `radius_nonneg`, once card ≥ 2 is given. The compositeness half is used only to switch that on.
  - Nothing about bound-state dynamics, charges, masses or generations plays any part. `charge_add` and `mass` are unused.
  - The write-up's own `pairWorld` argument shows the point: drop the counting clause and the result fails. So the result rests on a cardinality definition, not on the wild physics.
- **NOVELTY.** This is known. The whole economy argument for preons is that a small set of constituents is shared across many fermions. In the Harari–Shupe rishon model, two rishon types and their antiparticles build every quark and lepton, and each fermion is a combination of shared T and V rishons, such as e = T̄T̄T̄ and ν = V̄V̄V̄. So "no fermion has a private constituent" has always been a built-in feature of preon models, not a new result.
- **Searches:** "preon models economy fewer constituents than quarks and leptons shared constituents rishon".

**Verdict: don't keep it.** It's pigeonhole applied to a definition, and the conclusion is part of the textbook motivation for preons.

Sources:
- [Preon (Wikipedia)](https://EN.wikipedia.com/wiki/Preon)
- [Rishon model (Wikipedia)](https://EN.wikipedia.com/wiki/Rishon_model)
- [arXiv physics/0702113](https://arxiv.org/pdf/physics/0702113)
- [arXiv 0803.0223 – Harari–Shupe preon model](https://arxiv.org/pdf/0803.0223)
- [arXiv hep-ph/9709227](https://arxiv.org/pdf/hep-ph/9709227v1)
