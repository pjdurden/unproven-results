# Every star born in the same primordial domain as a Milky Way antistar is an antistar, and it shines in annihilation gamma rays exactly when it accretes

- Hypothesis: #63 Antistars exist in our galaxy ([file](../../hypotheses/063-antistars-exist-in-our-galaxy.md), [Lean](../../formal/H063.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [063-every-star-born-in-the-same-primordial-domain-as-a-milky-way-try2.lean](063-every-star-born-in-the-same-primordial-domain-as-a-milky-way-try2.lean)

## Result

In any world where the hypothesis holds, there is a source inside the Milky Way with this property. Take any star born from the same primordial domain (its "domain siblings"), wherever that star is now, inside the Galaxy or not. Then:

1. That star is made of antimatter (baryon number < 0). So no ordinary star shares a birth domain with the antistar.
2. Its gamma-ray luminosity follows the annihilation law L_γ = 2 f Ṁ c².
3. It is a gamma-ray source (L_γ > 0) if and only if it accretes ordinary matter (Ṁ > 0).

So one galactic antistar means its whole birth population is antimatter, including stars that have since left the Galaxy or moved far away. Any of them that takes in interstellar matter becomes a gamma-ray emitter, and any of them that does not stays dark in gamma rays. This points antistar searches at co-natal groups (clusters and stellar streams) rather than at single stars.

## How it follows from the hypothesis

1. The hypothesis gives a source s in the Milky Way whose birth domain has η(origin s) < 0. In other words, a primordial antimatter domain survived and made a star in our Galaxy. This source s is the witness.
2. Let t be any source with origin t = origin s. Rewriting gives η(origin t) = η(origin s) < 0.
3. Baryon-number conservation (`inherit`, the direction from η to B) turns this into baryonNumber t < 0. So t is an antistar.
4. Since baryonNumber t < 0, the `annihilation` law takes its first branch: gammaLum t = 2 f Ṁ_t c².
5. For the two-way link: f > 0 and c² > 0, with c = 299792458. If Ṁ_t > 0, the product 2 f Ṁ_t c² is positive. If Ṁ_t ≤ 0, the product is ≤ 0, which contradicts L_γ > 0.

## Why the hypothesis is needed

In `plainWorld` the only source is an ordinary star born in a matter domain (η = 1, B = 1). The only possible witness is that star, and it is its own domain sibling. But it is not made of antimatter, so Result fails. Only the survival of an antimatter domain that formed a galactic star supplies the witness. The converse also holds: Result gives a galactic source that is its own sibling, so it is an antistar, and `inherit` then gives η(origin s) < 0. So Result is exactly as strong as the hypothesis.

```lean
/-- Some Milky Way source has the property that every source born from the same primordial
domain (wherever it now is) is an antistar, obeys the annihilation law, and is a gamma-ray
emitter exactly when it accretes ordinary matter. -/
def Result (w : World) : Prop :=
  ∃ s : Fin w.nSrc, w.inMilkyWay s ∧
    ∀ t : Fin w.nSrc, w.origin t = w.origin s →
      w.baryonNumber t < 0 ∧
      w.gammaLum t = 2 * w.gammaFrac * w.accretion t * lightSpeed ^ 2 ∧
      (0 < w.gammaLum t ↔ 0 < w.accretion t)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The heading says "Every star born in the same primordial domain as a Milky Way antistar is an antistar." That reads as a claim about every Milky Way antistar. Result only says there exists *some* Milky Way source whose domain siblings are all antistars. The stronger universal reading does happen to follow from `inherit` (any antistar's domain has η<0). But it is not what Result states, so the English claims more than the Lean does. The body also adds interpretation that Result does not formalize: the hint about co-natal groups, clusters and streams, "stays dark in gamma rays", and "exactly as strong as the hypothesis". That last point is a separate claim that is not part of Result. If in doubt, answer NO.
- **FROM_WILD.** All of the content comes from the modelling assumptions, not from the wild claim:
  - (1) Siblings being antistars is just `inherit` applied to η(origin t)=η(origin s). Because the structure ties baryon sign to domain sign, it holds for any domain, so the fact that siblings share a sign is built in.
  - (2) The law L_γ = 2fṀc² is the `annihilation` field restated.
  - (3) "Gamma iff accretion" is arithmetic on that field, since f>0 and c²>0.
  - The hypothesis only supplies a witness s with η<0, which is enough to pick the `if` branch. That is a trivial instantiation. Result is basically Hypothesis ∧ (the structure's axioms applied to siblings). The authors themselves note Result ⇔ Hypothesis, so it is a restatement plus decoration.
- **NOVELTY.** The physics is the premise of the source paper itself. Dupourqué, Tibaldo & von Ballmoos (2021) look for antistars through gamma rays from interstellar matter accreting and annihilating on them (about 70 MeV p–p̄ signature). They combined accretion simulations with 14 Fermi candidates to set the limit of about 2.5 antistars per million stars. "Antimatter domain ⇒ the stars it forms are antimatter" is the standard assumption in antistar and patchy-baryogenesis models (e.g. Dolgov–Silk, Blinnikov et al.). The only new-sounding part, the co-natal-group search strategy, is not formalized in Result.
- **Verdict:** not worth keeping. It is a tautological unfolding of the model's axioms, and the physics content is the starting assumption of the cited literature.
- **Searches:** "antistars gamma-ray annihilation accretion interstellar matter Fermi candidates Dupourque".

Sources:
- [arXiv:2103.10073](https://arxiv.org/abs/2103.10073)
- [APS Physics synopsis](https://physics.aps.org/articles/pdf/10.1103/Physics.14.s50)
- [Physics World: are antimatter stars firing bullets of antihelium at Earth](https://physicsworld.com/a/are-antimatter-stars-firing-bullets-of-antihelium-at-earth)
- [NASA HEASARC HEAPOW: antistars in Fermi data](https://heasarc.gsfc.nasa.gov/docs/objects/heapow/archive/stars/antistars_fermi.html)
- [PoS ICRC2021 395/613](https://pos.sissa.it/395/613)
