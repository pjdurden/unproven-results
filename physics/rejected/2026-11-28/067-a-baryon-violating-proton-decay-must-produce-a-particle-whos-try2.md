# A baryon-violating proton decay must produce a particle whose baryon number differs from its charge

- Hypothesis: #67 Protons decay ([file](../../hypotheses/067-protons-decay.md), [Lean](../../formal/H067.lean))
- Date: 2026-11-28
- Status: REJECTED
- Lean: [067-a-baryon-violating-proton-decay-must-produce-a-particle-whos-try2.lean](067-a-baryon-violating-proton-decay-must-produce-a-particle-whos-try2.lean)

## Result
Assume the proton decays and baryon number is violated. Then some open proton decay channel has a product with two properties. It is strictly lighter than the proton (938.272 MeV), and its baryon number B is not equal to its electric charge Q.

Put another way, the hypothesis rules out any world where B = Q for every particle lighter than the proton. In such a world baryon number would just be electric charge under another name. In the real channel p → e⁺π⁰ the positron plays this role, with B = 0 and Q = 1.

## How it follows from the hypothesis
1. From the hypothesis, take an open proton channel F with positive rate whose total baryon number is not 1.
2. Every product a in F is lighter than the proton. Masses are nonnegative, so mass a is at most the total product mass. That total is below the proton mass by `kinematic`.
3. Suppose the claim fails. Then every product of F has B = Q. Step 2 says all products are lighter than the proton, so this holds for all of them, and the total baryon number of F equals the total of the products' charges, cast to ℚ.
4. Charge is conserved (`charge_cons`), so that charge total is the proton's charge, 1. The proton's baryon number is also 1. So the channel conserves baryon number, which contradicts step 1.

## Why the hypothesis is needed
The proof uses the baryon-violation conjunct directly. Proton decay alone is not enough. Consider a world where the proton decays at rate 1 into a lighter baryon X (800 MeV, Q = 1, B = 1) plus a neutral pion (Q = 0, B = 0). This decay conserves charge, conserves baryon number and is kinematically allowed. In that world B = Q for every species, so the Result fails. The theorem `needs` proves this.

```lean
/-- Some open proton decay channel has a product that is lighter than the proton and whose
baryon number differs from its electric charge. -/
def Result (w : World) : Prop :=
  ∃ F ∈ w.channels, 0 < w.rate w.proton F ∧
    ∃ a ∈ F, w.mass a < w.mass w.proton ∧ w.baryon a ≠ (w.charge a : ℚ)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches `Result` exactly: some open proton channel with positive rate has a product a with mass a < mass proton and B(a) ≠ Q(a). The "put another way" wording and the e⁺π⁰ example are just illustrations. They claim nothing more.
- **From wild: no. The argument is a few lines of bookkeeping.** The channel conserves charge, so ΣQ = 1. Baryon number is violated, so ΣB ≠ 1. Then Σ(B − Q) ≠ 0 over the products, so at least one product has B ≠ Q. That is a counting fact about any quantity that is conserved next to one that isn't. It contains no physics of proton decay. The baryon-violation conjunct is restated once (ΣB ≠ ΣQ) and then used to pick out one term.
- **The other parts add nothing.** The "lighter than the proton" condition comes straight from the modelling assumptions `kinematic` and `mass_nonneg` and says nothing about the hypothesis. The first conjunct (survival → 0) is never used. Taken together, the Result is "a B-violating, Q-conserving channel has a product where B and Q differ", which is a restatement of the hypothesis's second conjunct.
- **Not physically informative.** Requiring B ≠ Q for one particle is extremely weak. Every lepton, meson or photon satisfies it: the neutral pion has B = Q = 0, but the positron (B = 0, Q = 1) and neutrinos qualify. The real literature result is much stronger. It is the B−L selection rule, under which GUT-type decays like p → e⁺π⁰ and p → K⁺ν̄ satisfy ΔB = ΔL. This Result doesn't reach that and doesn't even force a lepton into the final state.
- **Novelty.** The underlying fact (if Q is conserved and B is not, the products must carry B and Q in different proportions) is elementary and implicit in every classification of proton decay modes. The B−L selection rule that does real work is well known. I ran one search on proton decay, B−L conservation and lepton final states.
- **Verdict:** not worth keeping. The result is trivial, it comes from a restatement of the hypothesis plus the modelling assumptions, and it is weaker than known physics.

Sources:
- [Proton decay (Wikipedia)](https://en.wikipedia.com/wiki/Proton_decay)
- [Two Nucleon (B−L)-Conserving Reactions Involving Tau Leptons](https://arxiv.org/pdf/1404.7776)
- [Testing Dirac leptogenesis with the CMB and proton decay](https://arxiv.org/pdf/2304.09893)
- [ΔL = 3 processes: Proton decay and LHC](https://arxiv.org/pdf/1802.04814)
- [Unravelling the Scalar Sector of Grand Unification](https://arxiv.org/pdf/2507.16605)
