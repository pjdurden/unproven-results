# Baryon-violating proton decay requires a lighter particle whose baryon number differs from its charge

- Hypothesis: #67 Protons decay ([file](../../hypotheses/067-protons-decay.md), [Lean](../../formal/H067.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [067-baryon-violating-proton-decay-requires-a-lighter-particle-wh-try2.lean](067-baryon-violating-proton-decay-requires-a-lighter-particle-wh-try2.lean)

## Result
Suppose protons decay through a channel that changes baryon number. Then some species strictly lighter than the proton has a baryon number B that differs from its electric charge Q.

The proton has B = Q = 1. If every species lighter than the proton had B = Q, every decay product would carry as much baryon number as charge, and charge conservation would then force baryon number to be conserved too. So once the proton decays in a way that breaks baryon number, the world must contain lighter matter with nonzero B − Q, such as the positron (B − Q = −1). Passing the proton's charge on to lighter particles is not enough.

## How it follows from the hypothesis
1. From the hypothesis, take an open proton channel F. It has a positive rate, and its total baryon number is not 1, the proton's B.
2. Every product s in F is strictly lighter than the proton. Write F = s + G. The kinematic condition gives m(s) plus the masses of G < m_p. Masses are nonnegative, so m(s) < m_p (lemma `light_of_mem`).
3. Suppose, for contradiction, that every species lighter than the proton has B = Q. By step 2 this holds for every product in F. So the total baryon number of F equals the total charge of F, cast to ℚ (lemma `cast_sum` moves the cast through the multiset sum).
4. Charge conservation gives total charge of F = Q(proton) = 1. So the total baryon number of F is 1 = B(proton), which contradicts step 1.

## Why the hypothesis is needed
Proton decay alone is not enough. The baryon violation is what forces the result. In `bcWorld` the proton really does decay, with rate 1, into a lighter species X (mass 900 MeV, Q = 1, B = 1) and a neutral species Y (mass 10 MeV, Q = 0, B = 0). This decay conserves both charge and baryon number and meets every modelling assumption. Every species there has B = Q, so Result fails. Charge conservation and kinematics only produce a lighter charged particle. A lighter particle with B ≠ Q appears only because the channel violates baryon number.

```lean
/-- Some species strictly lighter than the proton carries baryon number different from its
electric charge (nonzero B - Q). -/
def Result (w : World) : Prop :=
  ∃ s : Fin w.n, w.mass s < w.mass w.proton ∧ w.baryon s ≠ (w.charge s : ℚ)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English headline and Result say the same thing: some species lighter than the proton has B ≠ Q. Result does not require that species to appear in the decay channel. The English is consistent with this, since it only says the world "must contain lighter matter". The positron is given only as an example and is not claimed.
- **FROM_WILD.** The result does depend on the baryon-violation half of the hypothesis. bcWorld shows that a B-conserving decay is not enough, and the survival/Tendsto half is never used. But the dependence is trivial. Charge conservation is a modelling assumption. If B violation is put alongside it, the channel changes B − Q. A multiset sum can only change if some summand has B − Q ≠ 0, and the kinematic and mass-nonnegativity assumptions make that summand lighter than the proton. So the proof is just the contrapositive of "B = Q on every product plus Q conservation gives B conservation", which is one line of linear algebra. The wild content (that protons actually decay and matter is temporary) adds nothing. In effect the result restates "B is violated and Q is conserved" as "B − Q is violated". Physically it is the textbook point that the proton is the lightest baryon, so its decay needs lighter states that carry non-baryonic quantum numbers. For example, GUT modes like p → e⁺π⁰ conserve B − L, not B − Q. Not worth keeping.
- **NOVELTY.** One search: "proton decay baryon number violation charge conservation lighter particle B-L positron lightest baryon". It turned up the standard material: the proton is stable because it is the lightest baryon, and GUT p → e⁺π⁰ conserves B − L. Nothing states the exact "B ≠ Q" form, but it is an immediate consequence of known conservation-law reasoning. I'm calling it KNOWN in substance; I found no source stating it in this exact form.
- Sources: [Wikipedia: Proton decay](https://en.wikipedia.com/wiki/Proton_decay); [Proton Decay review, hep-ph/9210238](https://arxiv.org/pdf/hep-ph/9210238); [Proton decay from compositeness, 2211.02211](https://arxiv.org/pdf/2211.02211); [Intro to EFT, 1804.05863](https://arxiv.org/pdf/1804.05863)
