# The dark sector copies every ordinary mass line and has a hidden force at least as strong as each visible one

- Hypothesis: #81 A mirror universe shares our space ([file](../../hypotheses/081-a-mirror-universe-shares-our-space.md), [Lean](../../formal/H081.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [081-the-dark-sector-copies-every-ordinary-mass-line-and-has-a-hi-try2.lean](081-the-dark-sector-copies-every-ordinary-mass-line-and-has-a-hi-try2.lean)

## Result
Take a world in which mirror matter is the dark matter. Two things hold in it.

1. **Mass spectrum.** For every mass value m, there are at least as many non-ordinary (dark) species of mass m as there are ordinary species of mass m. Each line in the visible mass spectrum shows up in the dark spectrum, at least as many times.
2. **Hidden forces.** For every ordinary gauge force f, there is a force g that is not ordinary and has these two properties:
   - Every ordinary species has zero charge under g, so g is invisible to us.
   - The total squared coupling of the dark species to g is at least the total squared coupling of the ordinary species to f: ∑_{dark q} charge(q,g)² ≥ ∑_{ordinary p} charge(p,f)².

So whenever the visible sector has a nonzero coupling under a force, the dark sector has a self-interaction under a force we cannot feel, and that self-interaction is at least as strong as the visible one by this measure.

## How it follows from the hypothesis
1. Unpack the hypothesis to get the twin map σ on species and the mirror map τ on forces, together with their properties: injectivity, landing in the non-ordinary set, equal masses, and the charge relations.
2. **Mass spectrum.** Fix m. Send each ordinary species p of mass m to σ p. By step 1, σ p is non-ordinary and has mass m(σ p) = m(p) = m. Since σ is injective on the ordinary species, it stays injective on this subset. An injection from one finite set into another gives the inequality between their sizes.
3. **Hidden forces.** For an ordinary force f, take g = τ f. Step 1 puts g in forces \ ordinaryForces and gives charge(p, τ f) = 0 for every ordinary p.
4. Mirror charge equality, charge(σ p, τ f) = charge(p, f), rewrites ∑_p charge(p,f)² as ∑_p charge(σ p, τ f)².
5. Because σ is injective, this equals the sum of charge(q, τ f)² over the image σ(ordinary).
6. That image lies inside species \ ordinary, and every squared term is non-negative. So the sum over the image is at most the sum over all dark species.

## Why the hypothesis is needed
Without the hypothesis the dark sector does not have to have its own gauge force. Take the world with species {0, 1}, ordinary species {0}, a single force {0} that is ordinary, and every charge equal to 1. Dark matter is still present (species 1 has abundance 1). But the ordinary force has no non-ordinary partner, so part 2 fails. The theorem `needs` proves this.

```lean
def Result (w : World) : Prop :=
  (∀ m : ℝ, (w.ordinary.filter (fun p => w.mass p = m)).card ≤
      ((w.species \ w.ordinary).filter (fun q => w.mass q = m)).card) ∧
  (∀ f ∈ w.ordinaryForces, ∃ g ∈ w.forces \ w.ordinaryForces,
      (∀ p ∈ w.ordinary, w.charge p g = 0) ∧
      ∑ p ∈ w.ordinary, w.charge p f ^ 2 ≤
        ∑ q ∈ w.species \ w.ordinary, w.charge q g ^ 2)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** Both parts of the English claim follow Result. Part 1 is a card inequality for each mass value. Part 2 gives a non-ordinary g that ordinary species don't couple to, with Σ_dark charge(q,g)² ≥ Σ_ord charge(p,f)². The English is open that "at least as strong" means this sum-of-squared-couplings measure. One small problem: the "Why the hypothesis is needed" section describes a theorem called `needs` in a world where every charge is 1. The Lean shown has no such theorem. It has `notAlways`, which has all charges 0 and shows that ¬Hypothesis holds, not that Result fails. Result does still fail in that world, since forces \ ordinaryForces is empty, so I don't count this as a mismatch in the claim itself.
- **FROM_WILD.** Result is the hypothesis weakened, with nothing physical added:
  - Part 1 just turns "σ is injective, keeps mass and lands outside the ordinary set" into card(A) ≤ card(B). That is the pigeonhole principle.
  - Part 2 takes g = τ f and reads off charge(p, τ f) = 0 straight from the hypothesis. The inequality then needs only three facts: σ is injective, the sum over a subset is at most the sum over the superset, and squares are non-negative.
  - The wild part, "mirror matter IS the dark matter" (the abundance clause), is never used. Mass equality and the charge copy are the hypothesis itself, and the conclusion only puts them into a slightly weaker form. This is a restatement or special case, not a consequence.
- **NOVELTY.** In the literature this is simply the definition of exact-parity mirror matter. Each ordinary particle has a mirror partner of identical mass, and mirror particles interact among themselves through mirror copies of the SM gauge forces (for example a mirror photon), so mirror dark matter is self-interacting. Foot, arXiv:1401.3965 and earlier papers, states it directly. Search: "mirror matter exact parity same mass spectrum mirror photon self-interacting dark matter Foot".
- **Verdict:** don't keep it. It is a tautological repackaging of the model's definition and doesn't use the dark-matter claim.

Sources:
- [Foot, Mirror dark matter review (arXiv:1401.3965)](https://arxiv.org/abs/1401.3965v2)
- [Foot, Seven (and a half) reasons to believe in Mirror Matter (astro-ph/0102294)](https://arxiv.org/pdf/astro-ph/0102294)
- [Foot, Experimental implications of mirror matter-type dark matter (astro-ph/0309330)](https://arxiv.org/pdf/astro-ph/0309330)
