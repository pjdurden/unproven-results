# Species-bound black holes would appear above LEP energies and below LHC energies

- Hypothesis: #71 10^32 particle species weaken gravity ([file](../../hypotheses/071-10-32-particle-species-weaken-gravity.md), [Lean](../../formal/H071.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [071-species-bound-black-holes-would-appear-above-lep-energies-an-try1.lean](071-species-bound-black-holes-would-appear-above-lep-energies-an-try1.lean)

## Result
If roughly 10^32 species couple to gravity, then the threshold for making microscopic black holes is above 209 GeV and below 13600 GeV. 209 GeV is the highest collision energy LEP reached, and 13.6 TeV is the LHC collision energy. So under the hypothesis, LEP was too weak to make black holes and the LHC is strong enough to make them. That gives a sharp, falsifiable bracket: the absence of black holes at LEP fits the hypothesis, and their absence at the LHC counts against it.

## How it follows from the hypothesis
1. The threshold equals the cutoff Λ (`bh_at_cutoff`). With `planck_val`, the species bound becomes Λ² · N = (1.22·10^19)² = 1.4884·10^38.
2. Lower bound: suppose Λ ≤ 209. Since Λ > 0, Λ² ≤ 209² = 43681. With N ≤ 10^33 this gives Λ² N ≤ 4.3681·10^37. That is below 1.4884·10^38, which is a contradiction.
3. Upper bound: suppose Λ ≥ 13600. Then Λ² ≥ 1.8496·10^8. With N ≥ 10^31 this gives Λ² N ≥ 1.8496·10^39. That is above 1.4884·10^38, which is a contradiction.
4. So 209 < threshold < 13600.

## Why the hypothesis is needed
With ordinary physics (N = 1), the species bound sets Λ equal to the Planck mass, 1.22·10^19 GeV. That is far above any collider energy, so the upper bound fails. `needs` checks this with `mkWorld 1`. Both bounds depend on the size of N: the lower bound uses N ≤ 10^33, and the upper bound uses N ≥ 10^31.

```lean
/-- Microscopic black holes need more than LEP's top energy (209 GeV) and less than
the LHC collision energy (13600 GeV). -/
def Result (w : World) : Prop :=
  209 < w.bhThreshold ∧ w.bhThreshold < 13600
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The first sentence of the English matches Result: if N is between 10^31 and 10^33, then 209 < threshold < 13600. The rest of the English claims more than Result says:
  - "The LHC is strong enough to make them" does not follow. 13.6 TeV is the total collision energy of the protons. The partons that actually collide carry only part of it, so a threshold below 13.6 TeV does not mean the LHC can reach it.
  - Making a semiclassical black hole needs energies well above Λ, not near it. The model sets bhThreshold equal to the cutoff by assumption (`bh_at_cutoff`). It is not derived.
  - "Their absence at the LHC counts against it" is an interpretation of the data. It is not stated in Result. The useful information is in the arithmetic: Λ = M_P/√N gives about 386 GeV to 3.86 TeV for this range of N. The LEP and LHC numbers were picked as loose round bounds around that window, so the "sharp bracket" wording oversells it.
- **FROM_WILD.** Result does need the bounds on N, but this use is trivial. The hypothesis itself says the species bound with N ≈ 10^32 "puts Λ near 1 TeV." Result is that same statement with numbers attached: one line of algebra from the assumed relation Λ²N = M_P² plus the bh_at_cutoff identity. The only work left is the arithmetic. This is a restatement, not a consequence.
- **NOVELTY.** The claim that N ≈ 10^32 species puts the gravity cutoff at about M_P/√N ≈ TeV, which makes micro black holes and quantum gravity testable at the LHC, is the main point of the source papers. The title of 0710.4344 is "Black Hole Bound on the Number of Species and Quantum Gravity at LHC." Dvali 0806.3801 also says black holes can be as light as M_P/√N.
- **Verdict.** Not worth keeping. It restates the hypothesis's own headline in collider numbers, and the English adds a falsifiability claim that the formal Result does not support.
- **Search.** One query: "Dvali 10^32 species black holes LHC TeV species bound."

Sources:
- [Dvali & Redi, Black Hole Bound on the Number of Species and Quantum Gravity at LHC (arXiv:0710.4344)](https://arxiv.org/pdf/0710.4344)
- [Dvali, Black Holes and Large N Species Solution to the Hierarchy Problem (arXiv:0706.2050)](https://www.arxiv.org/abs/0706.2050)
- [Dvali, arXiv:0806.3801](https://arxiv.org/pdf/0806.3801)
- [Dvali & Lüst, arXiv:0912.3167](https://web3.arxiv.org/pdf/0912.3167)
