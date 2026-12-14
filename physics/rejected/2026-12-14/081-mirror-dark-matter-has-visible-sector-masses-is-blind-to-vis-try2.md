# Mirror dark matter has visible-sector masses, is blind to visible forces, and self-interacts through a hidden force

- Hypothesis: #81 A mirror universe shares our space ([file](../../hypotheses/081-a-mirror-universe-shares-our-space.md), [Lean](../../formal/H081.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [081-mirror-dark-matter-has-visible-sector-masses-is-blind-to-vis-try2.lean](081-mirror-dark-matter-has-visible-sector-masses-is-blind-to-vis-try2.lean)

## Result
Take any species that carries a nonzero share of the dark matter. Three things hold for it:

1. **Mass.** Its mass equals the mass of some ordinary (visible) species. Dark matter cannot sit at a mass that no visible particle has, so a 10 TeV WIMP-like relic is ruled out unless a visible particle already has that mass.
2. **No visible force.** It has zero coupling to every ordinary force. It is truly dark under every Standard-Model-like interaction. The World structure does not assume this; it is derived.
3. **A hidden force.** Suppose every visible species feels at least one visible force. Then the dark species is charged under some force that is not ordinary and that no ordinary species feels. So dark matter is forced to self-interact through a hidden gauge force. This is the source of dissipative, atom-forming dark matter.

The statement never mentions twins or the maps σ and τ. It is a property that any observer could check for each dark-matter carrier.

## How it follows from the hypothesis
1. **Lemma `in_image`, setup.** The images σ(ordinary) all lie in species \ ordinary, so the image Finset is a subset of the dark species.
2. **Rewriting the mirror sum.** σ is injective on ordinary, so `Finset.sum_image` turns the sum of abundance over ordinary of σ p into the sum of abundance over the image σ(ordinary).
3. **Splitting the dark sum.** `Finset.sum_sdiff` splits the sum over all dark species into the sum over the image plus the sum over the remainder. By `dm_def` and the hypothesis that the mirror sum equals `dmDensity`, the sum over the remainder is 0.
4. **Only twins carry dark matter.** Abundances are nonnegative, so every dark species outside the image has abundance 0. A dark species with positive abundance is therefore σ p for some ordinary p.
5. **Mass.** For such a q = σ p, mass equality gives mass q = mass p.
6. **No visible force.** The blindness clause gives charge (σ p) f = 0 for every ordinary force f.
7. **Hidden force.** If p feels some ordinary force f, with charge p f ≠ 0, take g = τ f. Then:
   - g is a non-ordinary force (τ maps into forces \ ordinaryForces).
   - The mirrored-charge clause gives charge (σ p) (τ f) = charge p f ≠ 0.
   - The clause that ordinary particles are blind to mirror forces gives charge p' (τ f) = 0 for every ordinary p'.

## Why the hypothesis is needed
Without the mirror hypothesis, nothing ties dark matter to the visible sector. The witness world in `needs` has one visible species, one dark species carrying all of the dark matter, and a single force that couples to everything. There, the dark-matter carrier feels the visible force, so part 2 of Result fails.

All of the hypothesis's physical content is used:
- the "all of the dark matter" clause, to locate the carriers (steps 1 to 4);
- mass equality (step 5);
- both blindness clauses (steps 6 and 7);
- the mirrored charges (step 7).

```lean
/-- Every species carrying a positive share of the dark matter (i) has the mass of some
ordinary species, (ii) is uncharged under every ordinary force, and (iii) provided every
ordinary species feels some ordinary force, is charged under a non-ordinary force that no
ordinary species feels (dark self-interaction). -/
def Result (w : World) : Prop :=
  ∀ q ∈ w.species \ w.ordinary, 0 < w.abundance q →
    (∃ p ∈ w.ordinary, w.mass q = w.mass p) ∧
    (∀ f ∈ w.ordinaryForces, w.charge q f = 0) ∧
    ((∀ p ∈ w.ordinary, ∃ f ∈ w.ordinaryForces, w.charge p f ≠ 0) →
      ∃ g ∈ w.forces \ w.ordinaryForces, w.charge q g ≠ 0 ∧
        ∀ p ∈ w.ordinary, w.charge p g = 0)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**Match.** Parts 1 to 3 of the English summary do match the Lean `Result`. But the English also says the hidden force is "the source of dissipative, atom-forming dark matter." `Result` contains nothing about dissipation, bound states or atoms. Being charged under some non-ordinary force g also doesn't by itself mean dark matter scatters off itself: the model has no dynamics, no massless or light mediator, and no sign or strength for the coupling. The line "a 10 TeV WIMP-like relic is ruled out" is a physics reading that goes beyond the abstract `mass` function. The English also points to a witness named `needs`, which isn't in the code shown; only `sat` and `notAlways` are. So the English claims more than the Lean states.

**From the wild part.** Each part of `Result` repeats a clause of `Hypothesis`:
- (i) is the clause `mass (σ p) = mass p`.
- (ii) is the clause `charge (σ p) f = 0`.
- (iii) combines `charge (σ p) (τ f) = charge p f` with `charge p (τ f) = 0`.

The only step that isn't a direct unpacking is the bookkeeping in steps 1 to 4: nonnegative abundances whose sum over the twins equals `dmDensity` must give zero abundance to every non-twin dark species. That is a fact about finite sums of nonnegative numbers, not physics. Removing σ and τ from the statement doesn't change this. It is the hypothesis's own definition of a mirror sector, rewritten for each dark-matter carrier. The physical bet (that a parity-doubled Standard Model sector exists and accounts for all of the dark matter) enters only as an assumption and is then restated. Nothing is derived that the hypothesis didn't already put in by hand. This is a restatement, not a consequence.

**Novelty.** One web search for mirror dark matter mass equality, self-interaction and dissipation found that the result is the textbook description of mirror dark matter. Foot's review says mirror particles have masses "identical to their ordinary matter counterparts" and that the dark matter (e′, H′, He′, O′…) self-interacts dissipatively through the mirror photon. Its only link to ordinary matter is photon–mirror-photon kinetic mixing with ε ~ 10⁻⁹. That kinetic mixing is a coupling that this formalisation's blindness clauses forbid, so the model also drops the very mechanism that makes mirror dark matter testable. Not worth keeping.

Sources:
- [Foot, Mirror dark matter: Cosmology, galaxy structure and direct detection (arXiv:1401.3965)](https://arxiv.org/pdf/1401.3965)
- [Foot, Galactic structure explained with dissipative mirror dark matter (arXiv:1304.4717)](https://arxiv.org/pdf/1304.4717)
- [Implications of mirror dark matter kinetic mixing for CMB anisotropies (arXiv:1208.6022)](https://arxiv.org/abs/1208.6022)
- [Evidence for mirror dark matter from the CDMS low energy electron recoil spectrum (arXiv:0909.3126)](https://arxiv.org/pdf/0909.3126)
