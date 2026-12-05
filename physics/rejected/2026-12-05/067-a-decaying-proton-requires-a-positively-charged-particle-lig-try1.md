# A decaying proton requires a positively charged particle lighter than the proton

- Hypothesis: #67 Protons decay ([file](../../hypotheses/067-protons-decay.md), [Lean](../../formal/H067.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [067-a-decaying-proton-requires-a-positively-charged-particle-lig-try1.lean](067-a-decaying-proton-requires-a-positively-charged-particle-lig-try1.lean)

## Result
In any World where the hypothesis holds, some particle species has positive electric charge and a mass strictly below 938.272 MeV, the proton mass. So the proton is not the lightest positively charged particle. In the real world this lighter particle is the positron.

## How it follows from the hypothesis
1. The hypothesis gives a decay channel F with a positive rate for the proton (the channel that violates baryon number).
2. Because charge is conserved, the charges of the decay products in F add up to the proton's charge, which is 1.
3. If a sum of integers over a multiset is positive, at least one term is positive. So some product `a` in F has positive charge (lemma `exists_pos_of_sum_pos`).
4. All masses are nonnegative, so the mass of any single member of F is at most the total mass of F (lemmas `sum_nonneg'` and `le_sum_of_mem`).
5. Because the decay must be kinematically allowed, the total mass of F is strictly less than 938.272. Combining this with step 4 gives `mass a < 938.272`, and step 3 gives `0 < charge a`.

## Why the hypothesis is needed
The model's other assumptions do not require any species lighter than the proton. A World with only one species (the proton) and no decay channels meets every structural assumption. In that World the proton is the only charged species and its mass is exactly 938.272, so the Result fails. The lighter charged particle exists only because the proton must decay into something: charge conservation forces positive charge among the products, and kinematics forces each product to be lighter.

```lean
/-- Some positively charged species is strictly lighter than the proton (938.272 MeV). -/
def Result (w : World) : Prop :=
  ∃ a : Fin w.n, 0 < w.charge a ∧ w.mass a < 938.272
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English says some species has positive charge and mass strictly below 938.272 MeV. That is exactly what `Result` says. The positron remark is extra commentary, not part of the formal claim.
- **From the wild part.** The baryon-violating part of the hypothesis is never used. The argument only needs one proton decay channel with a positive rate. It then uses three modelling assumptions: charge is conserved, the decay is kinematically allowed, and masses are nonnegative. Baryon numbers play no part. Also, the first conjunct (survival probability tends to 0) already implies the proton decays through some channel, so the "baryon number is violated" part adds nothing. The result therefore holds for any charged particle that decays at all, whether or not baryon number is conserved. It is just the general fact that a decaying charged particle needs a lighter particle with the same sign of charge, applied to the proton. This is basic charge conservation plus kinematics, not a consequence of grand unified theories. The "why the hypothesis is needed" section shows only that some decay is needed. It does not show that baryon violation is needed.
- **Novelty.** This is the textbook argument for why the electron is stable: it is the lightest charged particle, so charge conservation forbids it from decaying. Applied to the proton, the same argument is folklore. Real proton decay modes all contain e⁺ or μ⁺ for this reason, for example p→e⁺π⁰ and p→μ⁺π⁰. The result is trivial and well known. Not worth keeping.
- Search: "electron stable lightest charged particle charge conservation; proton decay must produce lighter positive particle positron". Results:
  - [Physics Today – how long does an electron live](https://physicstoday.aip.org/news/how-long-does-an-electron-live)
  - [Physics Forums – do electrons/positrons decay](https://www.physicsforums.com/threads/do-electrons-and-positrons-have-a-finite-lifetime.617778/)
  - [Britannica – charged leptons](https://www.britannica.com/science/subatomic-particle/Charged-leptons-electron-muon-tau)
  - [Matt Strassler](https://profmattstrassler.com/?p=1333)
