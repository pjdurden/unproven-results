# Mirror dark matter has zero total coupling to every visible force

- Hypothesis: #81 A mirror universe shares our space ([file](../../hypotheses/081-a-mirror-universe-shares-our-space.md), [Lean](../../formal/H081.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [081-mirror-dark-matter-has-zero-total-coupling-to-every-visible-try2.lean](081-mirror-dark-matter-has-zero-total-coupling-to-every-visible-try2.lean)

## Result
For every visible gauge force f, add up the abundance of each dark species times the size of its coupling to f. The total is exactly zero. This is a sum of non-negative terms, so positive and negative charges cannot cancel. Every dark species that is actually present is exactly neutral under every Standard-Model-like interaction. No dark component with nonzero abundance can feel a visible force, even a tiny or millicharged one. The bound covers all dark species, not just the twins, and the hypothesis never says what the non-twin dark species couple to.

## How it follows from the hypothesis
1. Let T be the image of the ordinary species under σ. Since each σ p is non-ordinary, T is a subset of the dark species D = species \ ordinary.
2. σ is injective on the ordinary species, so the sum of abundances over T equals the sum over p in ordinary of abundance(σ p). By the hypothesis, that is the dark-matter density.
3. By definition, the dark-matter density is also the sum of abundances over D. Split D into D \ T and T. The abundance sum over D \ T must then be 0.
4. Abundances are non-negative, so every dark species outside T has abundance exactly 0.
5. Split the weighted coupling sum over D the same way. The D \ T part vanishes because those abundances are 0 (step 4).
6. The T part vanishes too. Each element is a twin σ p, and twins are blind to ordinary forces: charge(σ p, f) = 0. So the total is 0.

## Why the hypothesis is needed
Take one visible species 0, one dark species 1 with abundance 1 (so all the dark matter), and one force 0 that is visible and couples to everything with charge 1. This is a valid World. Its dark matter has total visible coupling 1, not 0. Without the mirror structure, nothing stops the dark matter from feeling visible forces. The proof needs the saturation clause (twins are all the dark matter), injectivity of σ, and the blindness clause together. Saturation alone does not fix the twins' charges, and blindness alone does not rule out non-twin dark species.

```lean
/-- The abundance-weighted total magnitude of coupling of all dark (non-ordinary) species
to every visible force vanishes: dark matter is exactly neutral under all visible forces. -/
def Result (w : World) : Prop :=
  ∀ f ∈ w.ordinaryForces,
    ∑ p ∈ w.species \ w.ordinary, w.abundance p * |w.charge p f| = 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** Result says a sum of terms abundance × |charge| is zero. Every term is non-negative, so every term is zero. That means every dark species with nonzero abundance has zero coupling to every visible force. That is exactly what the English says. The English adds no claim beyond this.
- **FROM_WILD:** The Result is just the Hypothesis's own assumptions restated. "Twins are blind to ordinary forces" is assumed directly. The proof only adds bookkeeping: the twins make up all of the dark matter, abundances are non-negative, and σ is injective. Together these force any non-twin dark species to have zero abundance. Then blindness gives the result. Nothing about mirror particles having copied charges, equal masses, or their own mirror forces is used. Only the "blind" clause and the "twins are all the dark matter" clause matter. So this is a restatement of the modelling assumption, not a consequence of the wild idea.
- **Worse, the model gets the physics wrong.** The cited literature (Foot, Volkas and others) relies on photon–mirror-photon kinetic mixing, εFF′. That mixing gives mirror electrons and protons a tiny ordinary electric charge, about εe with ε ~ 10⁻⁹. This is what produces the direct-detection signal and the CMB effects in those papers. The Lean blindness clause sets ε = 0 by fiat. The English then advertises "not even millicharged" as if it were a derived result. In the real theory the Result is false, so it is not just an assumption carried through.
- **NOVELTY:** Mirror matter being neutral under the Standard Model forces at zeroth order is the founding premise of the scenario (Kobzarev–Okun–Pomeranchuk; Foot–Lew–Volkas). It is well known, and so is the ε correction to it.
- **Verdict:** Discard.

Sources:
- [Foot, Ignatiev, Volkas, "Physics of mirror photons" (astro-ph/0011156)](https://ar5iv.arxiv.org/html/astro-ph/0011156)
- [Foot, mirror dark matter review (arXiv:1401.3965)](https://arxiv.org/abs/1401.3965v1)
- [Kinetic mixing and CMB effects (arXiv:1208.6022)](https://arxiv.org/abs/1208.6022)
- [Direct detection explained with mirror dark matter (arXiv:1305.4316)](https://arxiv.org/pdf/1305.4316)
- [arXiv:0706.2694](https://arxiv.org/abs/0706.2694)
