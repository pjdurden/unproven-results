# Baryon-violating proton decay rules out baryon number being a rescaled electric charge among light states

- Hypothesis: #67 Protons decay ([file](../../hypotheses/067-protons-decay.md), [Lean](../../formal/H067.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [067-baryon-violating-proton-decay-rules-out-baryon-number-being-try2.lean](067-baryon-violating-proton-decay-rules-out-baryon-number-being-try2.lean)

## Result
Suppose protons decay through a channel that violates baryon number. Then, among the particles that weigh no more than the proton, baryon number cannot be a fixed multiple of electric charge. No constant q makes B(b) = q·Q(b) hold for every species b with mass at most 938.272 MeV. So among states at or below the proton mass, baryon number cannot just be electric charge under another name. It has to be an independent quantum number.

## How it follows from the hypothesis
1. Suppose some q has B(b) = q·Q(b) for every species with mass ≤ m_p. The proton belongs to this set and has B(p) = Q(p) = 1, so q = 1.
2. The hypothesis gives an open proton channel F with rate > 0 whose total baryon number is not 1.
3. The decay is kinematically allowed, so the product masses add up to less than m_p. All masses are nonnegative, so no single product weighs more than that sum. Every product therefore has mass below m_p, and the assumed relation applies to it.
4. Sum the relation over the products. The total baryon number of F equals q times the total electric charge of F, with the integer charges cast to rationals. This takes a short induction on the multiset.
5. The decay conserves charge, so the total charge of F equals Q(p) = 1. That makes the total baryon number of F equal to q·1 = 1 = B(p), which contradicts the baryon-violating clause of the hypothesis.

## Why the hypothesis is needed
The baryon-violating clause is what does the work. Without it, step 5 is no contradiction. If every proton decay conserves baryon number, or the proton cannot decay at all, nothing stops baryon number from being proportional to charge in the light sector. The theorem `needs` shows this with a world that has one species, the proton, and no decay channels. In that world B = Q holds for every species, so the Result fails.

```lean
/-- Among species no heavier than the proton, baryon number is not a fixed rational
multiple of electric charge. -/
def Result (w : World) : Prop :=
  ¬ ∃ q : ℚ, ∀ b : Fin w.n, w.mass b ≤ 938.272 → w.baryon b = q * (w.charge b : ℚ)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** Result says no rational q gives baryon(b) = q·charge(b) for every species with mass ≤ 938.272 MeV. The English says the same. Its line "it has to be an independent quantum number" is a little loose, but it is only a paraphrase and claims nothing extra.
- **FROM_WILD.** The proof is the contrapositive of a trivial fact. If B = q·Q on the states a decay can produce, then charge conservation already forces baryon conservation. So "B is violated while Q is conserved" gives "B is not a multiple of Q" in one step.
  - It uses only the baryon-violating clause, which is the Result restated in other words, plus the charge-conservation and kinematic assumptions, which are modelling choices. The wild physics part, that survival probability goes to 0 and every proton decays, is never used.
  - In the real world the Result is true without proton decay. The proton forces q = 1, but the positron has B = 0 and Q = 1. The electron, photon and neutrinos break it too. So the hypothesis contributes nothing physical.
  - The `needs` world only shows that a model with just the proton and no decays can make B = Q hold. That is a weak counterexample.
  - Verdict: near-tautological use of the hypothesis. Not worth keeping.
- **NOVELTY.** This is textbook material. Baryon number is an accidental global symmetry. Electric charge conservation alone does not forbid proton decay into lighter states, which is why B, unlike Q, can be violated. The search turned up no paper that states the "B ∝ Q" form explicitly, because it is trivial. Searched for: baryon number vs charge proportionality, accidental symmetry, proton decay.
  - https://arxiv.org/pdf/1311.5285
  - https://arxiv.org/pdf/2203.08771
  - https://arxiv.org/pdf/1503.02636
  - https://arxiv.org/pdf/1107.2666
  - https://en.wikipedia.org/wiki/Proton_decay

Sources:
- [Baryon Number Violation (arXiv:1311.5285)](https://arxiv.org/pdf/1311.5285)
- [Searches for Baryon Number Violation in Neutrino Experiments (arXiv:2203.08771)](https://arxiv.org/pdf/2203.08771)
- [Lectures on Physics Beyond the Standard Model (arXiv:1503.02636)](https://arxiv.org/pdf/1503.02636)
- [A dark force for baryons (arXiv:1107.2666)](https://arxiv.org/pdf/1107.2666)
- [Proton decay ,  Wikipedia](https://en.wikipedia.org/wiki/Proton_decay)
