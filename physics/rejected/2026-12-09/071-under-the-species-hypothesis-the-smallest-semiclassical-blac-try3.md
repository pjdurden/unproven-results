# Under the species hypothesis, the smallest semiclassical black hole weighs over 30,000 tonnes and has a Hawking temperature between 20 and 330 GeV

- Hypothesis: #71 10^32 particle species weaken gravity ([file](../../hypotheses/071-10-32-particle-species-weaken-gravity.md), [Lean](../../formal/H071.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [071-under-the-species-hypothesis-the-smallest-semiclassical-blac-try3.lean](071-under-the-species-hypothesis-the-smallest-semiclassical-blac-try3.lean)

## Result

With N species, gravity becomes strong at the length 1/Λ. The smallest black hole that ordinary semiclassical gravity can describe is therefore the one whose Schwarzschild radius 2M/M_P² equals 1/Λ. Its mass is M_min = M_P²/(2Λ).

If N lies between 10^31 and 10^33, this smallest black hole has two properties:

- It weighs more than 3 × 10^7 kg, the mass of a large ship.
- Its ordinary Hawking temperature T = M_P²/(8π M_min) lies strictly between 20 GeV and 330 GeV. That is the electroweak scale, the range of the W, Z, Higgs and top masses.

So the threshold object is not a Planck-mass relic. It is a heavy, macroscopic-mass black hole that glows like the electroweak sector.

## How it follows from the hypothesis

1. The species bound and `planck_val` give Λ²·N = (1.22·10^19)² = 1.4884·10^38.
2. Since N ≥ 10^31, Λ²·10^31 ≤ Λ²·N, so Λ² ≤ 1.4884·10^7. Since Λ > 0, this gives Λ < 3860 GeV.
3. Since N ≤ 10^33, Λ²·N ≤ Λ²·10^33, so Λ² ≥ 148840. This gives Λ > 385 GeV.
4. Algebra: T(M_min) = M_P² / (8π · M_P²/(2Λ)) = Λ/(4π).
5. Upper bound: Λ < 3860 < 3960 < 1320π, using π > 3. So T < 330 GeV.
6. Lower bound: 80π ≤ 320 < 385 < Λ, using π ≤ 4. So T > 20 GeV.
7. Mass: Λ < 3860 gives M_min = M_P²/(2Λ) > 1.9·10^34 GeV. Multiplying by 1.78266·10^-27 kg/GeV gives more than 3.38·10^7 kg.

## Why the hypothesis is needed

Every step uses a bound on N. The mass bound and the upper temperature bound need N ≥ 10^31. The lower temperature bound needs N ≤ 10^33.

The test case is the world with a single species (N = 1), which is otherwise a valid world. There Λ = M_P, so the threshold black hole has T = M_P/(4π) ≈ 10^18 GeV. Its mass is only about M_P/2, roughly 10^-8 kg. Both parts of the Result fail.

So the electroweak-scale temperature and the ship-scale mass come from the huge species count, not from the model's structure.

```lean
/-- Smallest semiclassical black hole: its Schwarzschild radius `2 M / M_P^2`
equals the cutoff length `1 / Λ`, so `M = M_P^2 / (2 Λ)` (GeV). -/
def minBHMass (w : World) : ℝ :=
  w.planckMass ^ 2 / (2 * w.cutoff)

/-- Hawking temperature (GeV) of a black hole of mass `M` (GeV), using the
observed Newton constant `G = 1 / M_P^2`: `T = M_P^2 / (8 π M)`. -/
def hawkingTemp (w : World) (M : ℝ) : ℝ :=
  w.planckMass ^ 2 / (8 * Real.pi * M)

/-- Kilograms per GeV of mass-energy. -/
def kgPerGeV : ℝ := 178266 / 10 ^ 32

/-- The smallest semiclassical black hole weighs more than 3e7 kg and its
Hawking temperature lies between 20 GeV and 330 GeV. -/
def Result (w : World) : Prop :=
  3 * 10 ^ 7 < minBHMass w * kgPerGeV ∧
  20 < hawkingTemp w (minBHMass w) ∧
  hawkingTemp w (minBHMass w) < 330
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim fits the Lean Result. 30,000 tonnes is 3×10^7 kg, and the temperature window is 20–330 GeV. The extra phrases in the narrative ("macroscopic-mass", "glows like the electroweak sector") are interpretation added on top, but they don't claim anything Result lacks.
- **FROM_WILD: it's a restatement.** The wild part does nothing except fix Λ = M_P/√N ≈ 0.4–3.9 TeV. After that, Result is just two rescalings of Λ that follow from the model's own definitions:
  - M_min = M_P²/(2Λ) = (√N/2)·M_P
  - T = Λ/4π, which is the textbook fact that a black hole of radius R has a temperature of about 1/(4πR).
  
  So Result is "Λ is near a TeV" written in different units. Nothing in it depends on the species physics beyond the bound N ∈ [10^31, 10^33]. The N = 1 counterexample only shows that the numbers depend on N, which nobody doubts.
- **The model contradicts itself.** `bh_at_cutoff` sets the black-hole formation threshold at Λ ≈ TeV, while Result says the smallest semiclassical black hole has mass ~10^34–10^35 GeV, more than 10^30 times Λ. The rest-frame Hawking temperature T = Λ/4π ≈ 30–300 GeV is a correct number. But calling the object a "heavy black hole that glows like the electroweak sector" adds no physical content. It just says T is about the inverse size, and the inverse size is about Λ.
- **Novelty: this is already in Dvali's papers.** The smallest Einsteinian black hole has mass ~√N·M_P and size L_* = √N·L_P = 1/Λ. Below that size it stops behaving semiclassically, and the criterion is stated in terms of its temperature. Searched: "Dvali species black hole smallest size sqrt(N) Planck length mass Hawking temperature cutoff".
  - [arXiv:0806.3801](https://arxiv.org/pdf/0806.3801) ([ar5iv](https://ar5iv.labs.arxiv.org/html/0806.3801)): the lowest mass above which black holes are Einsteinian is √N·M_P.
  - [arXiv:0912.3167](https://web3.arxiv.org/pdf/0912.3167): M* = M_P/√N is the inverse size of the smallest semiclassical black hole, stated with the temperature-change criterion.
  - [arXiv:1206.2365](https://ar5iv.arxiv.org/html/1206.2365): L_species = √N·L_P sets the size of the lightest quantum black holes.
  - The hypothesis papers themselves: [arXiv:0706.2050](https://www.arxiv.org/abs/0706.2050) ([ar5iv](https://ar5iv.labs.arxiv.org/html/0706.2050)) and [arXiv:0710.4344](https://web3.arxiv.org/abs/0710.4344).
  
  With N = 10^32 plugged in, these give the stated mass and temperature directly.
- **Verdict: not worth keeping.** The result is a trivial dimensional restatement of an existing literature result, and the model's two black-hole thresholds contradict each other.
