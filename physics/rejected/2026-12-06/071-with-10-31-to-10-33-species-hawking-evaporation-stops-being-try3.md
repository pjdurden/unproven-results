# With 10^31 to 10^33 species, Hawking evaporation stops being semiclassical for black holes between 10^9 g and 10^11 g

- Hypothesis: #71 10^32 particle species weaken gravity ([file](../../hypotheses/071-10-32-particle-species-weaken-gravity.md), [Lean](../../formal/H071.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [071-with-10-31-to-10-33-species-hawking-evaporation-stops-being-try3.lean](071-with-10-31-to-10-33-species-hawking-evaporation-stops-being-try3.lean)

## Result
Take the Hawking temperature of a black hole of mass M to be T_H(M) = M_P^2 / (8 π M), in natural units with M_P = 1.22 × 10^19 GeV. Take one gram to be 5.61 × 10^23 GeV. If 10^31 ≤ N ≤ 10^33, two things hold:

1. A black hole of 10^9 grams radiates at a temperature above the quantum-gravity cutoff, which is also the microscopic black-hole threshold. A typical Hawking quantum from it carries enough energy to form a black hole itself, so semiclassical evaporation no longer describes it.
2. A black hole of 10^11 grams radiates below that threshold.

So the mass where Hawking evaporation stops being semiclassical falls between 10^9 g and 10^11 g. In ordinary gravity it is near the Planck mass, about 10^-5 g. That is a shift of at least 14 orders of magnitude, and it reaches into the mass range of primordial black holes.

## How it follows from the hypothesis
1. **Upper bound on the cutoff.** The species bound says Λ² N = M_P² = 1.4884 × 10^38. With N ≥ 10^31 this gives Λ² ≤ 1.4884 × 10^7 < 3900², so Λ < 3900 GeV (lemma `cutoff_lt`).
2. **Lower bound on the cutoff.** With N ≤ 10^33, Λ² ≥ 1.4884 × 10^5 > 380², so Λ > 380 GeV (lemma `cutoff_gt`).
3. **The 10^9 g black hole is hot.** M = 5.61 × 10^32 GeV. Using π ≤ 4, 8πM ≤ 1.795 × 10^34, so T_H > 4000 GeV (lemma `temp9`).
4. **The 10^11 g black hole is cool.** M = 5.61 × 10^34 GeV. Using π > 3, 8πM > 1.35 × 10^36, so T_H < 380 GeV (lemma `temp11`).
5. **Combine.** The black-hole threshold equals Λ, so T_H(10^9 g) > 4000 > 3900 > Λ and T_H(10^11 g) < 380 < Λ (theorem `main`).

## Why the hypothesis is needed
The Hawking temperatures depend only on M_P. Where they sit relative to the cutoff depends entirely on N through Λ = M_P/√N. With N = 1 the cutoff is the Planck mass, 1.22 × 10^19 GeV. The 10^9 g black hole then has T_H < 2 × 10^4 GeV, about 15 orders of magnitude below the threshold, so the first part fails (theorem `needs`).

The first part needs N above about 1.3 × 10^30, so it relies on the hypothesis's lower bound N ≥ 10^31. The second part relies on the upper bound, N ≤ 10^33, which keeps the cutoff above about 380 GeV.

```lean
/-- One gram expressed in GeV (1 g is about 5.61e23 GeV). -/
def gram : ℝ := 561 * 10 ^ 21

/-- Hawking temperature of a black hole of mass `M` (GeV), in GeV:
`T = M_P^2 / (8 π M)` in natural units. -/
def hawkingTemp (w : World) (M : ℝ) : ℝ :=
  w.planckMass ^ 2 / (8 * Real.pi * M)

/-- A 10^9 gram black hole radiates above the microscopic black hole threshold,
while a 10^11 gram black hole radiates below it. -/
def Result (w : World) : Prop :=
  w.bhThreshold < hawkingTemp w (10 ^ 9 * gram) ∧
    hawkingTemp w (10 ^ 11 * gram) < w.bhThreshold
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** Result only checks two numbers: bhThreshold < T_H(10^9 g) and T_H(10^11 g) < bhThreshold. The English says much more, none of it formalized:
  - Evaporation "stops being semiclassical."
  - A typical Hawking quantum can form a black hole. In fact the typical quantum energy is about 3T, not T.
  - There is a single crossover mass between 10^9 and 10^11 g. This needs monotonicity, which Result does not state.
  - This is a shift of 14 orders of magnitude from the Planck mass.
  - It reaches the primordial black hole mass range.

  The English also contradicts the model's own docstring. That docstring says "black holes of mass near Λ are the smallest semiclassical ones," which makes bhThreshold a *mass* threshold of about 1 TeV (about 10^-21 g). On that reading a 10^9 g black hole is far above threshold and fully semiclassical. Result compares a Hawking *temperature* to a field that the model defines as a *mass* threshold. The "semiclassical breakdown" reading comes from relabelling that field in the English, not from the Lean.
- **FROM_WILD:** Result does depend numerically on N, and it uses both bounds. But the comparison T_H(M) vs M_P/√N is the same as comparing the black hole size r_s with the species length √N/M_P (or M with √N·M_P/8π). That is Dvali's general species-length criterion with N = 10^31 to 10^33 substituted in and 1 g ≈ 5.61e23 GeV multiplied through. It is a special case of known physics, not a consequence that rests on the wild claim itself.
- **NOVELTY:** Known in the literature:
  - Dvali's papers say black holes smaller than the species length L_N = √N·L_P are not semiclassical, because they evaporate too fast into N species.
  - Dvali–Gomez–Lüst 2012 call the black hole at that size the lightest quantum black hole ("Planckion").
  - For N ≈ 10^32, that size corresponds to masses of order 10^10–10^11 g, which is this "result."
  - Search used: "Dvali species black hole size smaller than species length not semiclassical Hawking evaporation mass sqrt(N) M_P."
  - Sources: https://arxiv.org/pdf/0806.3801 ; https://ar5iv.labs.arxiv.org/html/0806.3801 ; https://ar5iv.arxiv.org/html/1206.2365 ; https://ar5iv.arxiv.org/html/0912.3167 ; https://arxiv.org/pdf/1004.3744 ; https://arxiv.org/html/2403.19604v3
- **Verdict:** Don't keep it. It is numerical arithmetic on the known species criterion, and the English overclaims and contradicts the model's own definition of bhThreshold.
