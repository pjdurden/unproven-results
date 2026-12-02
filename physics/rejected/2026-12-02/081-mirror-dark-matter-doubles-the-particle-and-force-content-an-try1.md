# Mirror dark matter doubles the particle and force content and requires a mass-matched invisible dark species

- Hypothesis: #81 A mirror universe shares our space ([file](../../hypotheses/081-a-mirror-universe-shares-our-space.md), [Lean](../../formal/H081.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [081-mirror-dark-matter-doubles-the-particle-and-force-content-an-try1.lean](081-mirror-dark-matter-doubles-the-particle-and-force-content-an-try1.lean)

## Result
In any world satisfying the hypothesis, three things hold:

1. **Species count.** At least half of all particle species are invisible: #species ≥ 2 · #ordinary.
2. **Force count.** At least half of all gauge forces are hidden: #forces ≥ 2 · #ordinaryForces.
3. **A matched dark species.** Some non-ordinary species has strictly positive cosmological abundance, has exactly the mass of some visible species, and has zero coupling to every visible force.

Observation alone says only that the dark-matter density is positive. Under the hypothesis, that one number forces a doubled particle and force spectrum. It also forces at least one populated dark species that has a visible mass but no visible interactions.

## How it follows from the hypothesis
1. A general counting lemma (`double_card`) handles parts 1 and 2. Take an injective map `g` that sends a subset `s ⊆ t` into `t \ s`. Then `g(s)` has the same size as `s` and lies inside `t \ s`. Also `#(t \ s) + #s = #t`. Together these give `2·#s ≤ #t`.
2. Apply the lemma to the twin map σ, which is injective on the ordinary species and lands in the non-ordinary species. This gives part 1.
3. Apply the lemma to the mirror-force map τ, which is injective on the ordinary forces and lands in the non-ordinary forces. This gives part 2.
4. By the hypothesis, the dark-matter density equals the sum of `abundance (σ p)` over the ordinary species `p`. Observation says this density is positive. If every term in the sum were ≤ 0, the sum would be ≤ 0, which is a contradiction. So some ordinary `p` has a twin `σ p` with positive abundance.
5. That twin `σ p` has the properties part 3 needs:
   - it is non-ordinary;
   - its mass equals the mass of `p` (equal-mass twins);
   - its coupling to every ordinary force is zero (twins are blind to ordinary forces).

## Why the hypothesis is needed
Consider a world with one visible species, one dark species, and a single force that is visible. All the World axioms hold, including positive dark matter. But #forces = 1 < 2 = 2 · #ordinaryForces, so part 2 fails. Without mirror forces, nothing makes the force content double. Likewise, without twins, nothing ties the dark sector's masses or its blindness to visible forces back to the visible spectrum.

```lean
def Result (w : World) : Prop :=
  2 * w.ordinary.card ≤ w.species.card ∧
  2 * w.ordinaryForces.card ≤ w.forces.card ∧
  ∃ q ∈ w.species \ w.ordinary, 0 < w.abundance q ∧
    ∃ p ∈ w.ordinary, w.mass q = w.mass p ∧ ∀ f ∈ w.ordinaryForces, w.charge q f = 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim tracks Result closely. "At least half of all species are invisible" matches 2·#ordinary ≤ #species. The same holds for forces. Part 3 matches exactly: positive abundance, mass equal to some visible species, and zero coupling to every ordinary force. The headline says "doubles", but the body correctly says ≥, so I do not count this as overclaiming.
- **FROM_WILD: NO.** Result is just the hypothesis unpacked; no physics is derived.
  - Parts 1 and 2 are the trivial counting fact that an injective map from s into t \ s gives 2|s| ≤ |t|. Here that map is σ (or τ), which the hypothesis assumes directly.
  - Part 3 has three pieces:
    - Positive abundance comes from the pigeonhole fact that a positive sum of terms has a positive term. It uses the assumed equation Σ abundance(σ p) = dmDensity together with dm_pos.
    - Equal mass and zero visible coupling are simply copied from the conjuncts of the hypothesis.
  - The "wild" content is that mirror matter actually exists and is the dark matter. That is postulated as data. Nothing in the Result depends on mirror-sector dynamics, cosmology, or any observable consequence: no mirror stars, no n–n′ oscillation, no kinetic mixing.
  - The "Why the hypothesis is needed" counterexample only shows that the conclusion repeats the hypothesis. It is not evidence that the hypothesis does real work.
  - This is a weakened restatement and a special case, so it is not worth keeping.
- **NOVELTY: KNOWN.** The literature describes mirror matter as doubling the particle spectrum. Mirror partners have exactly the same masses and couplings, and they interact with ordinary matter only very weakly (essentially through gravity, plus kinetic mixing). Foot, Lew and Volkas (1991) and Foot's reviews present this as the definition of the model. It is not a consequence derived from it.
- **Search:** "mirror matter doubles particle content mirror dark matter same masses Foot Volkas".
- **Sources:**
  - [Mirror matter (Wikipedia)](https://en.wikipedia.org/wiki/Mirror_matter)
  - [Experimental implications of mirror matter-type dark matter (Foot, astro-ph/0309330)](https://arxiv.org/pdf/astro-ph/0309330)
  - [ar5iv version of astro-ph/0309330](https://ar5iv.arxiv.org/html/astro-ph/0309330)
  - [Unbroken versus broken mirror world (hep-ph/0006027)](https://ar5iv.arxiv.org/html/hep-ph/0006027)
  - [astro-ph/0407623](https://ar5iv.labs.arxiv.org/html/astro-ph/0407623)
  - [hep-ph/0507294](https://arxiv.org/pdf/hep-ph/0507294v2)
  - [E6 Unification and the Hidden Sector (1105.6286)](https://arxiv.org/pdf/1105.6286)
