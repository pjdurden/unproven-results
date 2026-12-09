# A black hole at the cutoff would have a Hawking temperature above 10^14 Planck masses

- Hypothesis: #71 10^32 particle species weaken gravity ([file](../../hypotheses/071-10-32-particle-species-weaken-gravity.md), [Lean](../../formal/H071.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [071-a-black-hole-at-the-cutoff-would-have-a-hawking-temperature-try2.lean](071-a-black-hole-at-the-cutoff-would-have-a-hawking-temperature-try2.lean)

## Result
Take a black hole whose mass equals the predicted formation threshold Λ. Compute its Hawking temperature with ordinary semiclassical gravity and the observed Newton constant G = 1/M_P², using T_H = M_P² / (8π M). Under the hypothesis, this temperature exceeds 10^14 M_P. The black hole would radiate quanta more than 10^14 times the Planck energy, and more than 10^29 times its own mass. So the TeV-scale black holes that the hypothesis predicts cannot be the black holes of ordinary semiclassical gravity with the observed Newton constant. Something has to change at Λ: either gravity becomes strongly coupled there, or the black holes are governed by an effective Newton constant that is N times larger.

## How it follows from the hypothesis
1. The threshold equals the cutoff (`bh_at_cutoff`), so T_H = M_P² / (8πΛ). Showing T_H > 10^14 M_P is the same as showing 8π·10^14·Λ < M_P, after multiplying through by the positive quantity 8πΛ and dividing by M_P > 0.
2. Square the left side: (8π·10^14·Λ)² = 64·10^28·π²·Λ².
3. Since π < 3.15, this is less than 64·3.15²·10^28·Λ² ≈ 6.35·10^30·Λ², which is less than 10^31·Λ².
4. The hypothesis gives N ≥ 10^31, so 10^31·Λ² ≤ N·Λ². The species bound gives N·Λ² = M_P².
5. So (8π·10^14·Λ)² < M_P². Both sides are positive, so 8π·10^14·Λ < M_P, which by step 1 gives T_H > 10^14 M_P.

## Why the hypothesis is needed
In general T_H / M_P = √N / (8π). With N = 1, the cutoff is M_P itself and T_H = M_P/(8π), which is far below 10^14 M_P. The result only holds because N is enormous, roughly N > (8π·10^14)² ≈ 6·10^30. That is the content of the wild claim. The proof uses only the lower bound N ≥ 10^31 from the hypothesis.

```lean
/-- Semiclassical Hawking temperature (GeV) of a black hole of mass `M` (GeV),
computed with the observed Newton constant `G = 1 / M_P^2`: `T = M_P^2 / (8 π M)`. -/
def hawkingTemp (w : World) (M : ℝ) : ℝ :=
  w.planckMass ^ 2 / (8 * Real.pi * M)

/-- A black hole at the formation threshold would be trans-Planckian hot:
its naive Hawking temperature exceeds 10^14 Planck masses. -/
def Result (w : World) : Prop :=
  (10 : ℝ) ^ 14 * w.planckMass < hawkingTemp w w.bhThreshold
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**MATCH.** The one-line English claim ("Hawking temperature above 10^14 Planck masses") does match `Result`. The longer write-up says more than the Lean does:
- It says the black hole radiates "more than 10^29 times its own mass." That is T/M = N/(8π) ≳ 4·10^29. It is true under the hypothesis, but `Result` doesn't state it.
- It also concludes that these "cannot be the black holes of ordinary semiclassical gravity" and that "something has to change at Λ." That is interpretation, and nothing in Lean proves it.

Since the English claims more than `Result`, the answer is NO.

**FROM_WILD.** Under the model, T_H/M_P = √N/(8π) exactly. So `Result` is just N > (8π·10^14)² ≈ 6.3·10^30, which is weaker than the hypothesis's lower bound N ≥ 10^31. That makes it a rescaled restatement of the hypothesis's lower bound on N, not a consequence that rests on it in any substantial way. The physics is also empty:
- Plugging the observed G into a black hole of mass Λ ≪ M_P gives a trans-Planckian temperature for any N. A sub-Planck-mass "black hole" with the observed G is never semiclassical, since its Schwarzschild radius is smaller than its Compton wavelength. The large N only changes the numerical size of the ratio.
- The modelling assumption `bh_at_cutoff` (threshold mass = Λ) does not match Dvali–Redi. In their picture the smallest semiclassical black hole has size ~1/Λ, mass ~M_P²/Λ = √N·M_P, and T_H ~ Λ. So the "paradox" comes from the model's own wrong mass assignment, not from the wild claim.
- The proposed fix ("an effective Newton constant N times larger at Λ, or strong coupling there") is just the definition of the species cutoff.

**NOVELTY.** The relation T_H ≈ M_P²/M_BH and the statement that a black hole of size Λ⁻¹ has mass ~M_P²/Λ and temperature ~Λ are both in Dvali–Redi itself (arXiv:0710.4344). The breakdown of semiclassical gravity below M_P²/Λ is the main content of the species-bound papers. Searched: "Dvali species black hole mass cutoff Hawking temperature effective Newton constant…"

Verdict: not worth keeping. It restates the hypothesis through a mis-specified modelling assumption.

Sources:
- [Dvali & Redi, Black Hole Bound on the Number of Species and Quantum Gravity at LHC (arXiv:0710.4344)](https://arxiv.org/pdf/0710.4344)
- [ar5iv version of 0710.4344](https://ar5iv.labs.arxiv.org/html/0710.4344)
- [Dvali, arXiv:0706.2050](https://www.arxiv.org/abs/0706.2050)
- [Gravity Cutoff in Theories with Large Numbers of Species (arXiv:0804.0769)](https://ar5iv.labs.arxiv.org/html/0804.0769)
