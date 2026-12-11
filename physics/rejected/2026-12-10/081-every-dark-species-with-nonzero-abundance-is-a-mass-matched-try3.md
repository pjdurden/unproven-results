# Every dark species with nonzero abundance is a mass-matched copy of a visible particle that feels no visible force

- Hypothesis: #81 A mirror universe shares our space ([file](../../hypotheses/081-a-mirror-universe-shares-our-space.md), [Lean](../../formal/H081.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [081-every-dark-species-with-nonzero-abundance-is-a-mass-matched-try3.lean](081-every-dark-species-with-nonzero-abundance-is-a-mass-matched-try3.lean)

## Result
Take any dark (non-ordinary) species that is actually present in the universe, meaning its abundance is positive. Then there is a visible particle `p` with these properties:
- the dark species has exactly the same mass as `p`;
- the dark species has zero charge under every visible force;
- for each visible force `f`, there is a hidden force `g`, outside the visible ones, that `p` does not feel. The dark species couples to `g` with exactly the charge that `p` has under `f`.

So the hypothesis allows exotic dark species that are not twins, for example a WIMP-like particle charged under a visible force. The result shows that every such species must have zero cosmological abundance. All of the dark matter that is actually present is dark to visible forces and has its own copy of the visible forces.

## How it follows from the hypothesis
1. Let `D = species \ ordinary` be the dark species and `T = σ(ordinary)` the set of twins. The twin map sends ordinary particles into `D`, so `T ⊆ D`.
2. `σ` is injective on the ordinary particles. Re-indexing the sum over `T` by its preimage gives `∑_{x∈T} abundance x = ∑_{p∈ordinary} abundance(σ p)`. By the abundance clause of the hypothesis, this equals `ρ_DM`.
3. By definition, `ρ_DM = ∑_{x∈D} abundance x`. Splitting `D` into `T` and `D \ T` gives `∑_{D\T} abundance = 0`.
4. Suppose a dark species `q` with positive abundance were not a twin. Then `q ∈ D \ T`. Abundances are non-negative, so `abundance q ≤ ∑_{D\T} abundance = 0`, which is a contradiction. So `q = σ p` for some ordinary `p` (lemma `twin_of_pos`).
5. With `q = σ p`, the mass clause gives `mass q = mass p`.
6. For each visible force `f`, the charge clause gives three facts: `charge q f = 0`, `charge q (τ f) = charge p f`, and `charge p (τ f) = 0`. The force-map clause puts `g = τ f` in `forces \ ordinaryForces`.

## Why the hypothesis is needed
Some worlds contain a dark species that carries visible charge and makes up all of the dark matter. The world below has species `{0, 1}` with ordinary `{0}`, and the only force is the visible force `0`. Every charge equals 1, and species 1 has abundance 1. Here species 1 has positive abundance but charge 1 under a visible force, so `Result` fails. The argument needs three clauses that `Result` does not mention: twin abundance saturates `ρ_DM`, twins are blind to visible forces, and every visible force has a distinct mirror force.

```lean
def Result (w : World) : Prop :=
  ∀ q ∈ w.species \ w.ordinary, 0 < w.abundance q →
    ∃ p ∈ w.ordinary, w.mass q = w.mass p ∧
      ∀ f ∈ w.ordinaryForces, w.charge q f = 0 ∧
        ∃ g ∈ w.forces \ w.ordinaryForces, w.charge q g = w.charge p f ∧ w.charge p g = 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English headline and the bullet list say what `Result` says: any dark species with positive abundance has the same mass as some visible `p`, zero charge under every visible force, and for each visible force `f` a hidden force `g` with `charge q g = charge p f` and `charge p g = 0`. It doesn't claim more than that. One flaw is in the supporting text. The "Why the hypothesis is needed" section says the counterexample has "every charge equals 1". But the Lean `notAlways` witness sets `charge := fun _ _ => 0`. That witness fails for another reason: there is only one force and it is visible, so `forces \ ordinaryForces = ∅` and no `τ f` or `g` can exist. It does not fail because the dark species carries visible charge. So the stated reason the hypothesis is needed doesn't match the Lean witness, but `Result` itself is described correctly.
- **FROM_WILD.** `Result` just unpacks the hypothesis's definitions. The hypothesis says twins exist with matched mass and mirrored charges, and that they make up all the dark matter. The only step that does any work turns "twins carry all the dark-matter density" into "every dark species with positive abundance is a twin". That step is a fact about finite sums of non-negative numbers: if a subset accounts for the whole total, the rest has zero total. After that, the twin properties come straight from the hypothesis clauses. No mirror-matter physics is used: no symmetry argument, no cosmology, no dynamics, no neutron oscillation. In words, it says "if all dark matter is mirror twins, then every dark particle that is present is a mirror twin." That restates the assumption. The non-negative-abundance condition and the definition `dm_def` are modelling assumptions, not part of the hypothesis.
- **NOVELTY.** This is the definition of mirror dark matter in the literature: mirror partners with the same mass and their own copies of the gauge forces, linked to ordinary matter only by gravity and weak kinetic mixing. Foot's reviews state it directly ([arXiv:1401.3965](https://arxiv.org/abs/1401.3965v1), [astro-ph/0407623](https://arxiv.org/abs/astro-ph/0407623), [0706.2694](https://www.arxiv.org/pdf/0706.2694)), and so does [Wikipedia: Mirror matter](https://Www.Wikipedia.org/wiki/Mirror_matter).
- **Verdict:** not worth keeping. It is a bookkeeping restatement of the hypothesis and the physics adds nothing.
