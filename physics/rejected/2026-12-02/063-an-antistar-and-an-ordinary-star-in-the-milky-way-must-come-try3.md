# An antistar and an ordinary star in the Milky Way must come from two different primordial domains whose asymmetries η do not share a sign

- Hypothesis: #63 Antistars exist in our galaxy ([file](../../hypotheses/063-antistars-exist-in-our-galaxy.md), [Lean](../../formal/H063.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [063-an-antistar-and-an-ordinary-star-in-the-milky-way-must-come-try3.lean](063-an-antistar-and-an-ordinary-star-in-the-milky-way-must-come-try3.lean)

## Result
Suppose the Milky Way contains at least one ordinary star, meaning a source with positive baryon number. The Sun is one. Then:

- at least two primordial domains survived baryogenesis (`2 ≤ nReg`);
- two Milky Way sources formed from different domains; and
- the baryon-to-photon asymmetries of those two domains satisfy η₁·η₂ ≤ 0.

In plain terms: if the Galaxy holds one antistar and one ordinary star, its stars cannot all have formed from a single primordial domain. Their birth material came from at least two separate domains. In one of them η is negative, and in the other η is zero or positive.

The standard picture says a galaxy forms from material of a single sign. One observed antistar is enough to rule that out for the Milky Way, given that the Milky Way also contains an ordinary star.

## How it follows from the hypothesis
1. The hypothesis gives a Milky Way source s with baryon number below 0 and η(origin s) < 0.
2. Take an ordinary Milky Way star t with baryon number above 0. Its baryon number is not negative. Baryon-number inheritance (`inherit`) then says η(origin t) is not negative, so η(origin t) ≥ 0.
3. Suppose origin s and origin t were the same domain. Step 1 would give that domain η < 0 and step 2 would give it η ≥ 0, which is a contradiction. So origin s ≠ origin t.
4. Two different elements of `Fin nReg` can exist only if nReg ≥ 2. The proof uses the fact that the two indices differ and that each is below nReg.
5. A negative number times a non-negative number is ≤ 0, so η(origin s)·η(origin t) ≤ 0.

## Why the hypothesis is needed
`plainWorld` has one ordinary star at the galactic centre, formed from the only domain, which has η = 1. The premise holds because an ordinary star sits in the Milky Way. But there is only one domain, so `2 ≤ nReg` fails. Without an antistar from an antimatter domain, nothing forces the Galaxy's stars to come from more than one primordial domain.

```lean
/-- If the Milky Way contains an ordinary (positive baryon number) star, then at least two
primordial domains survived, and two Milky Way sources formed from distinct domains whose
asymmetries η have opposite (weak) sign. -/
def Result (w : World) : Prop :=
  (∃ t : Fin w.nSrc, w.inMilkyWay t ∧ 0 < w.baryonNumber t) →
    2 ≤ w.nReg ∧
    ∃ s t : Fin w.nSrc, w.inMilkyWay s ∧ w.inMilkyWay t ∧ w.origin s ≠ w.origin t ∧
      w.eta (w.origin s) * w.eta (w.origin t) ≤ 0
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH, NO.** The English says more than Result does.
  - The English says "in one of them η is negative, and in the other η is zero or positive." Result only says η(origin s)·η(origin t) ≤ 0. That allows both domains to have η = 0, or one to have η = 0 and the other any value. Result never says either domain has η < 0.
  - Result says nothing about an antistar. Its only premise is an ordinary star. The antistar only appears when you combine Result with the Hypothesis. The headline ("an antistar and an ordinary star… must come from two different domains") is stated as if it were Result.
  - "Do not share a sign" is looser than the weak product ≤ 0.
  - The closing line ("one observed antistar is enough to rule out a single-sign galaxy") is commentary. Result does not formalize it.
- **FROM_WILD, NO.** The argument is close to circular.
  - The Hypothesis already contains the conjunct η(origin s) < 0. The `inherit` modelling axiom says an ordinary star comes from a domain with η ≥ 0.
  - So the two stars have different origins by an elementary sign contradiction. nReg ≥ 2 follows because Fin has two distinct elements. The product being ≤ 0 is sign arithmetic.
  - Almost all of the content sits in the `inherit` axiom, which is a modelling assumption. The wild part is only used to supply one negative-η domain. That makes Result a restatement: "an antimatter domain and a matter domain are two domains."
  - None of the physics content is used: accretion, annihilation luminosity, gammaFrac, mass, position.
- **NOVELTY, KNOWN.** Antistars as relics of separate antimatter domains from inhomogeneous baryogenesis is the founding premise of the literature, not a consequence of it. Dolgov–Silk 1993 introduced it, and Bambi–Dolgov 2007 and Blinnikov–Dolgov–Postnov developed it. The Dupourque 2021 candidate search is framed around the same idea.
  - Search: "antistars Milky Way separate antimatter domains inhomogeneous baryogenesis Dolgov Silk".
  - Sources: [astro-ph/0702350 (Bambi & Dolgov, Antimatter in the Milky Way)](https://ar5iv.arxiv.org/html/astro-ph/0702350), [2112.15255](https://arxiv.org/pdf/2112.15255), [2201.04529](https://arxiv.org/pdf/2201.04529v1), [0901.2100 (Baryogenesis and cosmological antimatter)](https://arxiv.org/pdf/0901.2100), [2205.14644](https://arxiv.org/pdf/2205.14644.pdf), [0806.4554](https://web3.arxiv.org/pdf/0806.4554).
- **Verdict: not worth keeping.** Result is a tautology given the modelling axioms, and the English overstates it.
