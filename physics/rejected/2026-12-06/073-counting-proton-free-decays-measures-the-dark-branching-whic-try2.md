# Counting proton-free decays measures the dark branching, which comes out at about one percent

- Hypothesis: #73 Neutrons decay into the dark ([file](../../hypotheses/073-neutrons-decay-into-the-dark.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [073-counting-proton-free-decays-measures-the-dark-branching-whic-try2.lean](073-counting-proton-free-decays-measures-the-dark-branching-whic-try2.lean)

## Result
If the hypothesis holds in a World, then the fraction of free-neutron decays with no proton in the final state rounds to one percent: it is at least 1/200 and below 3/200.

The proof gives more than this. In every World, a decay channel with nonzero rate and no proton must contain a dark particle. So the proton-free rate always equals the dark rate, and the Result holds exactly when the Hypothesis holds. For experiments, this means the hypothesis can be tested by counting decays that produce no proton. No dark particle has to be detected.

## How it follows from the hypothesis
1. `mass_le_sum`: masses are nonnegative, so each particle's mass is at most the total mass of its final state. With energy conservation, this means every product of a decay that actually occurs is lighter than the neutron.
2. `sum_nonpos_of`: a multiset sum of integers that are all at most 0 is itself at most 0.
3. `protonFree_dark`: take a channel with nonzero rate and no proton, and suppose it contains no dark particle.
   - Baryon conservation then fixes the baryon sum at 1.
   - Each product is visible and lighter than the neutron (step 1).
   - So any product with positive baryon number would have to be the proton (`light_baryon`), and the proton is absent.
   - Every baryon number is therefore at most 0, so the sum is at most 0 (step 2).
   
   This contradicts the sum being 1, so the channel contains a dark particle.
4. `ind_eq`: using step 3, the dark-decay indicator of the rate equals the proton-free indicator of the rate at every final state:
   - Channels with a proton are excluded from both.
   - Proton-free channels with positive rate are dark decays.
   - Channels with zero rate contribute 0 to both.
5. `darkRate_eq`: so the total dark rate equals the total proton-free rate.
6. `main`: substituting this into the hypothesis's bounds 1/200 ≤ darkRate/totalRate < 3/200 gives the Result. `reverse` makes the same substitution in the other direction.

## Why the hypothesis is needed
The proton-free fraction equals the dark branching in every World. So the window [1/200, 3/200) for the proton-free fraction comes entirely from the claimed one-percent dark branching. The frozen sample World with dark branching 0 falls outside it. `needs` takes the World from `notAlways`, where the Hypothesis fails, and uses `reverse` to show that the Result fails there too.

```lean
/-- Total rate of free-neutron decays whose final state contains no proton. -/
def protonFreeRate (w : World) : ℝ :=
  ∑' s, Set.indicator {s | w.proton ∉ s} w.rate s

/-- The fraction of neutron decays producing no proton rounds to one percent. -/
def Result (w : World) : Prop :=
  1 / 200 ≤ protonFreeRate w / w.totalRate ∧ protonFreeRate w / w.totalRate < 3 / 200
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The "## Result" paragraph matches the Lean Result: the proton-free fraction lies in [1/200, 3/200). The headline and the follow-up paragraph claim more. They say that counting proton-free decays "measures" the dark branching, that the two quantities are equivalent in every World, and that experiments can test the idea without detecting a dark particle. The equivalence claim is a side lemma (`reverse`), not part of Result. The experimental claim goes beyond what was formalised. Also, "about one percent" in the headline is really a hard rounding window, not a measured value.
- **FROM_WILD.** The step that matters, "proton-free fraction = dark branching," never uses the Hypothesis. It follows from the model's own assumptions alone: `baryon_cons`, `light_baryon`, `energy_cons` and `mass_nonneg`. Those make every proton-free channel with nonzero rate contain a dark particle. The Hypothesis's 1% window is then copied over unchanged through an identity that holds in every World. So the Result is the Hypothesis rewritten through a modelling identity. `needs` just confirms this: Result and Hypothesis are logically the same statement in every World. The setup also builds the conclusion in. `DarkDecay` is defined as "contains a dark particle and no proton," and `light_baryon` says the proton is the only visible baryon light enough, so the two counts are equal by construction.
- **NOVELTY.** The idea is the starting premise of Fornal and Grinstein, not a new finding. In their paper, Br(n → p + anything) ≈ 99% and the missing ~1% is the dark branch. That missing 1% is exactly the gap between the beam and bottle lifetimes, because the beam method counts protons. Saying "non-proton decays equal dark decays" restates their setup. The Lean file even defines `beamLifetime` as 1/protonRate, which shows this is already built into the model. One search (Fornal–Grinstein, branching fraction, beam/bottle, proton-free final state) turned up the original paper and later reviews that state this directly.
- **Verdict:** this isn't worth keeping. It is a renamed restatement of the hypothesis through a modelling identity, and the identity is already the core of the source paper.

Sources:
- [Fornal & Grinstein, arXiv:1801.01124](https://arxiv.org/pdf/1801.01124v2)
- [OSTI: Dark Matter Interpretation of the Neutron Decay Anomaly](https://www.osti.gov/pages/biblio/1436537-dark-matter-interpretation-neutron-decay-anomaly)
- [Fornal 2023 review, arXiv:2306.11349](https://web3.arxiv.org/pdf/2306.11349)
- [Neutron's Dark Secret (review)](https://ar5iv.arxiv.org/html/2007.13931)
- [arXiv:1810.00862](https://ar5iv.labs.arxiv.org/html/1810.00862)
