# Every populated dark species has a visible-particle mass, and each visible force has a hidden copy

- Hypothesis: #81 A mirror universe shares our space ([file](../../hypotheses/081-a-mirror-universe-shares-our-space.md), [Lean](../../formal/H081.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [081-every-populated-dark-species-has-a-visible-particle-mass-and-try3.lean](081-every-populated-dark-species-has-a-visible-particle-mass-and-try3.lean)

## Result
In any world where the mirror hypothesis holds, two things are true:

1. **Dark mass spectrum.** Every dark species with nonzero abundance has exactly the mass of some visible particle. So dark matter cannot sit at a new mass scale, such as a generic WIMP mass. Its populated masses lie inside the visible mass spectrum (proton-like, electron-like and so on). This is a testable restriction on dark matter itself.
2. **Hidden forces.** For every visible force `f` there is a force `g` with three properties:
   - `g` is not visible.
   - No visible particle couples to `g`.
   - The dark sector holds a full copy of the visible "mass and charge table" of `f` under `g`. For every mass `m` and charge `c`, the number of dark species with mass `m` and `g`-charge `c` is at least the number of visible species with mass `m` and `f`-charge `c`.

## How it follows from the hypothesis
1. Call the twin map σ and the mirror-force map τ. Let `I` be the set of all twins of visible species. Since every twin is dark, `I` is a subset of the dark species `D`.
2. σ is injective, so the abundance summed over `I` equals the sum of the twins' abundances. By hypothesis that sum is the whole dark-matter density.
3. Split the sum over `D` into a sum over `I` plus a sum over `D \ I`. The dark-matter definition says the sum over `D` is also the density, so the sum over `D \ I` is zero.
4. Abundances are non-negative, so every species in `D \ I` has zero abundance. Therefore a dark species with positive abundance is in `I`: it is a twin `σ p` of some visible `p`. Twins have equal mass, so its mass equals the mass of `p`. This proves part 1.
5. For a visible force `f`, take `g = τ f`. This force is not visible. Visible particles have zero charge under mirror forces, so no visible particle couples to `g`.
6. Fix a mass `m` and a charge `c`. σ sends each visible species with mass `m` and `f`-charge `c` to a dark species with mass `m` and `g`-charge `c`, because twins keep their mass and carry copied charges. σ is injective on these species, so the count inequality holds. This proves part 2.

## Why the hypothesis is needed
Take a world with one visible species of mass 1, one dark species of mass 2 and abundance 1, and a single force. This is a valid World. But its only populated dark species has a mass that matches no visible particle, so part 1 fails. Part 2 also fails, because the only force is visible.

The proof uses every clause of the hypothesis that matters here: twins are dark, σ is injective, twins have equal mass, charges are copied under mirror forces, visible particles are blind to mirror forces, and the twins carry all of the dark matter.

```lean
/-- (1) Every dark species with positive abundance has the mass of some visible species.
(2) Every visible force has a non-visible partner force that no visible species couples to,
under which the dark sector contains at least as many species of each (mass, charge) pair
as the visible sector has under the original force. -/
def Result (w : World) : Prop :=
  (∀ q ∈ w.species \ w.ordinary, 0 < w.abundance q →
      ∃ p ∈ w.ordinary, w.mass q = w.mass p) ∧
  (∀ f ∈ w.ordinaryForces, ∃ g ∈ w.forces \ w.ordinaryForces,
      (∀ p ∈ w.ordinary, w.charge p g = 0) ∧
      ∀ m c : ℝ,
        (w.ordinary.filter (fun p => w.mass p = m ∧ w.charge p f = c)).card ≤
        ((w.species \ w.ordinary).filter (fun q => w.mass q = m ∧ w.charge q g = c)).card)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim follows Result. Part (1) is the mass statement restricted to dark species with positive abundance. Part (2) is a non-visible force g with no visible coupling, plus the injective count inequality. Some lines are commentary, not part of Result: "cannot sit at a generic WIMP mass" and "testable restriction". They are fair readings of part (1) and add no new content, so I count this as a match. The counterexample world is also correct.
- **Not from the wild part.** Result is the definition of Hypothesis, slightly weakened.
  - Part (2) is just g = τ f. Visible species have zero charge under τ f, and σ restricted to a filter is injective. Each piece is a clause of the hypothesis, so this step only unpacks it.
  - Part (1) needs one extra step. The twins carry all of the dark-matter density, and the dark-matter definition makes it a sum of non-negative abundances. So every non-twin dark species has zero abundance. That is bookkeeping on a finite sum of non-negative terms, not physics.
  - The physical content ("dark matter = an exact mirror copy, so its spectrum is the visible spectrum") was written into the hypothesis's clauses on equal mass and on twins being all the dark matter. Nothing in the result goes beyond what the hypothesis already says.
  - The hypothesis is also stronger than real mirror-matter models in one respect. It requires that all dark matter is twins. The literature doesn't require this, and other dark components are allowed.
- **Known.** Unbroken mirror parity gives mirror particles exactly the ordinary masses and couplings. Dark matter made of mirror protons, electrons and so on, at ordinary mass scales, is the standard picture. Sources:
  - Foot, "Mirror matter-type dark matter": https://arxiv.org/abs/astro-ph/0407623
  - Foot, "Mirror dark matter: Cosmology, galaxy structure and direct detection": https://arxiv.org/abs/1401.3965v1
  - Okun, "Mirror particles and mirror matter: 50 years of speculation and search": https://arxiv.org/pdf/hep-ph/0606202
  - Search used: "mirror matter dark matter mirror particles same masses as ordinary particles mirror proton mirror electron Foot".
- **Verdict.** Not worth keeping. The result is a tautology about the model and adds nothing beyond the hypothesis's own clauses.
