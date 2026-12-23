# The birth-domain asymmetry of some Milky Way star guarantees annihilation gamma rays whenever a star made from that material accretes

- Hypothesis: #63 Antistars exist in our galaxy ([file](../../hypotheses/063-antistars-exist-in-our-galaxy.md), [Lean](../../formal/H063.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [063-the-birth-domain-asymmetry-of-some-milky-way-star-guarantees-try2.lean](063-the-birth-domain-asymmetry-of-some-milky-way-star-guarantees-try2.lean)

## Result

Some source in the Milky Way has a primordial birth domain whose baryon asymmetry η settles the question by itself. Take any star in any admissible world, born from a domain with that same value of η. If it accretes interstellar matter at a positive rate, its gamma-ray luminosity is strictly positive. So the source's η value alone guarantees that every star made from such material is a gamma-ray emitter once it accretes. Nothing about the star's mass, position, accretion rate or gamma fraction needs to be known.

This property is also sufficient: the Lean file proves the converse. Result is therefore an equivalent, testable form of the hypothesis. The claim about the primordial plasma (the value of η) turns into a claim about gamma-ray emission for every possible star.

## How it follows from the hypothesis

1. The hypothesis gives a source s inside the Milky Way whose birth domain has η(origin s) < 0. This value is the witness.
2. Take any world w′ and any source s′ in it whose birth domain has the same η. Rewriting gives η′(origin s′) < 0.
3. Baryon-number conservation (`inherit` in w′) makes s′ an antibaryonic lump: baryonNumber′ s′ < 0.
4. Since s′ is antimatter, the annihilation law in w′ picks the active branch: L_γ = 2 f′ Ṁ′ c².
5. f′ > 0, Ṁ′ > 0 and c > 0, so L_γ > 0.
6. Converse: suppose Result holds with witness s, and assume η(origin s) ≥ 0. A probe world with one ordinary star carrying that η, accreting 1 kg/s, has L_γ = 0. That contradicts Result. So η(origin s) < 0, and `inherit` makes s an antistar. This gives back the hypothesis.

## Why the hypothesis is needed

In `plainWorld` the only star comes from a domain with η = 1. A probe world with η = 1 and an ordinary star accreting 1 kg/s is consistent with every axiom, and that star emits no gamma rays. So Result fails in `plainWorld`. Result holds exactly when the galaxy contains an antistar from an antimatter domain: the hypothesis is both necessary and sufficient for it.

```lean
/-- Some Milky Way source has a primordial birth-domain asymmetry η such that any star,
in any admissible world, formed from a domain with that η is a strictly positive
gamma-ray emitter as soon as it accretes ordinary matter. -/
def Result (w : World) : Prop :=
  ∃ s : Fin w.nSrc, w.inMilkyWay s ∧
    ∀ (w' : World) (s' : Fin w'.nSrc),
      w'.eta (w'.origin s') = w.eta (w.origin s) →
        0 < w'.accretion s' → 0 < w'.gammaLum s'
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The Result header in English is roughly right. The body of the claim goes further than Result does, in three ways:
  - **"Equivalent":** It calls Result an "equivalent" form of the hypothesis. That depends on a converse theorem that is not part of Result.
  - **"Testable":** It calls Result "testable". Result quantifies over every admissible `World'`, which is a statement about the model, not something you could observe.
  - **"Nothing… needs to be known":** It says nothing about the star needs to be known. But Result does assume a positive accretion rate, and it gets f>0 and c>0 from the model's axioms.
  
  A hostile reading gives NO.
- **FROM_WILD:** Result holds only because of the model's own axioms, `inherit` and `annihilation`. Once you have the witness s with η<0, the rest is just those two axioms. Every possible star with that η is an antistar because of `inherit`, and it shines when it accretes because of `annihilation`, which defines L_γ = 2fṀc² for antistars.

  So the "for any star in any world with this η" condition is just a roundabout way of writing η(origin s)<0. The file's own converse proves the two are equivalent. Result is the hypothesis restated through the definitions, and contains no new physics.
- **NOVELTY:** Antimatter falling onto an antistar and annihilating into gamma rays is the standard way people search for antistars. Dupourqué, Tibaldo & von Ballmoos (2021) used Bondi–Hoyle accretion onto antistars, with annihilation peaking near 70 MeV and cutting off at the proton mass. That analysis gave 14 candidates in the Fermi 4FGL-DR2 catalogue and an upper limit of about 2.5 antistars per 10⁶ stars nearby.
- **Verdict:** Not worth keeping. It is a restatement of the hypothesis plus the model's own annihilation axiom, and the idea is already in the literature.
- **Search run:** "antistar accretion annihilation gamma-ray luminosity Fermi candidates Dupourque 2021"
- **Sources:**
  - [arXiv:2103.10073](https://arxiv.org/abs/2103.10073)
  - [APS Physics synopsis](https://physics.aps.org/articles/pdf/10.1103/Physics.14.s50)
  - [PoS ICRC2021](https://pos.sissa.it/395/613)
  - [HEASARC HEAPOW](https://heasarc.gsfc.nasa.gov/docs/objects/heapow/archive/stars/antistars_fermi.html)
  - [Physics World](https://physicsworld.com/?p=94541)
