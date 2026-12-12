# Microscopic black holes at the species cutoff cannot be ordinary Schwarzschild black holes: their Hawking temperature would exceed their mass by 29 to 32 orders of magnitude

- Hypothesis: #71 10^32 particle species weaken gravity ([file](../../hypotheses/071-10-32-particle-species-weaken-gravity.md), [Lean](../../formal/H071.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [071-microscopic-black-holes-at-the-species-cutoff-cannot-be-ordi-try2.lean](071-microscopic-black-holes-at-the-species-cutoff-cannot-be-ordi-try2.lean)

## Result
Take the smallest microscopic black hole the model allows, with mass equal to the threshold Λ. Treat it as an ordinary four-dimensional Schwarzschild black hole with the observed Newton constant G = 1/M_P². Its Hawking temperature is T_H = M_P²/(8πΛ). If about 1e32 species exist, then

  1e29 · Λ < T_H < 1e32 · Λ.

So the naive thermal energy per emitted quantum would be more than 1e29 times the object's whole rest energy. A black hole like that could not radiate even one Hawking quantum. Ordinary Einstein gravity with the observed G cannot describe the threshold black holes predicted by the species picture, so they must be strongly quantum objects. The ratio T_H/Λ is pinned within three orders of magnitude.

## How it follows from the hypothesis
1. From the species bound, M_P² = Λ²·N. Microscopic black holes form at the cutoff, so the threshold mass is Λ.
2. Substituting gives T_H = Λ²N/(8πΛ), so T_H/Λ = N/(8π). The proof keeps this as the cleared-denominator inequality, with 8πΛ > 0.
3. Lower bound: π ≤ 4 gives 1e29·8π ≤ 32·1e29 < 1e31 ≤ N. Multiplying by Λ² > 0 gives 1e29·Λ·(8πΛ) < Λ²N, which is 1e29·Λ < T_H.
4. Upper bound: π > 3 gives N ≤ 1e33 < 24·1e32 ≤ 1e32·8π. Multiplying by Λ² gives Λ²N < 1e32·Λ·(8πΛ), which is T_H < 1e32·Λ.

## Why the hypothesis is needed
With a single species (N = 1), the bound gives Λ = M_P and T_H/Λ = 1/(8π) ≈ 0.04. That is an ordinary Planck-scale black hole whose Hawking temperature sits below its mass, so the Result fails. The 29 to 32 orders of magnitude come only from N being about 1e32. In the Lean proof, `needs` shows this for the world with N = 1.

```lean
/-- Hawking temperature (GeV) of a 4D Schwarzschild black hole of mass `M` (GeV),
computed with the observed Newton constant `G = 1 / M_P^2`: `T = M_P^2 / (8 π M)`. -/
def hawkingTemp (w : World) (M : ℝ) : ℝ :=
  w.planckMass ^ 2 / (8 * Real.pi * M)

/-- A threshold-mass black hole, treated as an ordinary Schwarzschild black hole,
would have Hawking temperature between 1e29 and 1e32 times its own mass. -/
def Result (w : World) : Prop :=
  (10 : ℝ) ^ 29 * w.bhThreshold < hawkingTemp w w.bhThreshold ∧
    hawkingTemp w w.bhThreshold < (10 : ℝ) ^ 32 * w.bhThreshold
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH fails.** The Lean `Result` only says 1e29·Λ < M_P²/(8πΛ) < 1e32·Λ. The English goes further. It says these objects "cannot be ordinary Schwarzschild black holes", that they "could not radiate even one Hawking quantum", and that they "must be strongly quantum objects". It also says Einstein gravity "cannot describe" them. None of that is in the formal statement. The English also cites a theorem called `needs` that doesn't appear in what was submitted (only `sat` and `notAlways`).
- **FROM_WILD fails.**
  - (a) The proof is trivial. Put M_P² = Λ²N into T = M_P²/(8πΛ) and you get T/Λ = N/(8π). Then bound N between 1e31 and 1e33. The hypothesis only provides the number that gets plugged in, and the "result" is just N/(8π) rewritten. That is a restatement.
  - (b) The surprising part doesn't come from the wild claim. It comes from a modelling error. The model sets `bhThreshold = cutoff`, so the smallest black hole has *mass* Λ. In the species picture, Λ⁻¹ is the smallest semiclassical black-hole *size*. The matching mass is M_P²/Λ ≈ NΛ, and its Hawking temperature is about Λ, which is perfectly consistent. So the "29–32 orders of magnitude" paradox comes from mixing up mass and inverse radius. It is not a consequence of N ~ 1e32. If the threshold mass were set correctly, the inequality would go away.
- **NOVELTY: KNOWN.** Dvali–Redi and Dvali (2008) already say that black holes smaller than Λ⁻¹ are not semiclassical. They give the threshold black hole a mass of M_P²/Λ with T_H ~ Λ. Dvali–Gomez–Lüst call the lightest such object a quantum black hole ("Planckion"). The physical conclusion is already in the literature, and the new numeric version comes from the modelling error above.
- **Verdict:** discard.
- **Search:** "Dvali species bound smallest black hole size 1/Lambda mass M_P^2/Lambda Hawking temperature".

Sources:
- [arXiv:0710.4344 (Dvali–Redi)](https://web3.arxiv.org/abs/0710.4344)
- [arXiv:0706.2050](https://www.arxiv.org/abs/0706.2050)
- [arXiv:0804.0769 (Dvali, Gravity Cutoff in Theories with Large Numbers of Species)](https://ar5iv.labs.arxiv.org/html/0804.0769)
- [arXiv:0812.1940](https://ar5iv.labs.arxiv.org/html/0812.1940)
- [arXiv:0912.3167](https://ar5iv.arxiv.org/html/0912.3167)
- [arXiv:1206.2365 (Dvali–Gomez–Lüst)](https://web3.arxiv.org/pdf/1206.2365)
- [arXiv:0806.3801](https://arxiv.org/pdf/0806.3801)
