# A black hole the size of the species cutoff length weighs tens of thousands of tonnes

- Hypothesis: #71 10^32 particle species weaken gravity ([file](../../hypotheses/071-10-32-particle-species-weaken-gravity.md), [Lean](../../formal/H071.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [071-a-black-hole-the-size-of-the-species-cutoff-length-weighs-te-try2.lean](071-a-black-hole-the-size-of-the-species-cutoff-length-weighs-te-try2.lean)

## Result
In four-dimensional general relativity (natural units, G = 1/M_P²), a black hole of mass M has Schwarzschild radius r_s = 2M/M_P². Set that radius equal to the cutoff length 1/Λ. The black hole then has mass

M_Λ = M_P² / (2Λ).

If the number of species N is between 10^31 and 10^33, two things follow:

1. M_Λ is between 3 × 10^7 kg and 4 × 10^8 kg. That is roughly the mass of a large ship, using 1 GeV = 1.78266 × 10⁻²⁷ kg.
2. M_Λ is at least 10^30 times the model's black-hole threshold `bhThreshold` (which is about 1 TeV).

So the hypothesis says gravity becomes strong at the length 1/Λ ≈ 10⁻¹⁹ m. But under Einstein gravity, a black hole that small is not a TeV object. It weighs hundreds of thousands of tonnes, and the gap from the TeV threshold that the model assumes grows in proportion to N. With one species, the same object weighs about 10⁻⁸ kg, the ordinary Planck-scale result.

## How it follows from the hypothesis
1. (`key`) The species bound says Λ²N = M_P². Use it to remove M_P² from M_Λ = M_P²/(2Λ). This gives M_Λ = ΛN/2. The mass grows linearly with the number of species.
2. (`main`, mass squared) Using Λ²N = M_P² again, the mass in kilograms, m = M_Λ·c with c = 1.78266 × 10⁻²⁷ kg/GeV, satisfies m² = M_P²·N·c²/4. The proof uses `linear_combination` with the species bound. Since M_P = 1.22 × 10^19 GeV, this is m ≈ 3.44 × 10^7·√(N/10^31) kg.
3. (`mass_window`) The hypothesis gives 10^31 ≤ N ≤ 10^33, and m ≥ 0. So m² lies between about 1.18 × 10^15 and 1.18 × 10^17, which puts m between 3 × 10^7 and 4 × 10^8 kg.
4. (`main`, ratio) The model sets bhThreshold = Λ. Step 1 gives M_Λ / bhThreshold = N/2 ≥ 5 × 10^30, so 10^30 · bhThreshold ≤ M_Λ.

## Why the hypothesis is needed
Without a huge N, the result fails. In the world with a single species (N = 1), Λ = M_P and M_Λ = M_P/2 ≈ 6.1 × 10^18 GeV ≈ 1.1 × 10⁻⁸ kg. That is far below 3 × 10^7 kg, and the ratio to bhThreshold is only 1/2. Both the tonnage and the 10^30 gap come entirely from the factor N/2 in step 1. That factor is only enormous because the hypothesis supplies about 10^32 species.

```lean
/-- Conversion factor from GeV to kilograms. -/
def gevToKg : ℝ := 178266 / 10 ^ 32

/-- Mass (in GeV) of a 4D general-relativity black hole whose Schwarzschild radius
`2 M / M_P^2` equals the cutoff length `1 / Λ`. -/
def cutoffBlackHoleMass (w : World) : ℝ := w.planckMass ^ 2 / (2 * w.cutoff)

/-- A black hole as small as the quantum-gravity cutoff length weighs between
3e7 and 4e8 kg, and is at least 1e30 times heavier than the assumed black-hole threshold. -/
def Result (w : World) : Prop :=
  3 * 10 ^ 7 ≤ cutoffBlackHoleMass w * gevToKg ∧
  cutoffBlackHoleMass w * gevToKg ≤ 4 * 10 ^ 8 ∧
  10 ^ 30 * w.bhThreshold ≤ cutoffBlackHoleMass w
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The core numbers do match the Lean `Result`: 3e7 kg ≤ M_Λ ≤ 4e8 kg, and 10^30·bhThreshold ≤ M_Λ. The English says more than that, though:
  - It contradicts itself on size. The title says "tens of thousands of tonnes" and the body says "hundreds of thousands of tonnes". The range is actually 3×10⁴ to 4×10⁵ t.
  - It claims the gap "grows in proportion to N", gives a value for the N=1 world (about 10⁻⁸ kg), and adds a physical reading ("gravity becomes strong at 10⁻¹⁹ m… not a TeV object"). `Result` states none of these.
  - Under a strict "no more" standard, it fails.
- **FROM_WILD.** This is a plug-in calculation, not a consequence of the wild claim.
  - The species bound turns the formula into M_Λ = M_P²/(2Λ) = √N·M_P/2. Putting N ∈ [10³¹, 10³³] into that closed form is the kind of trivial, instantiated use of the hypothesis that counts as NO.
  - The "10^30 × bhThreshold" part does not tell us anything about the world. It just shows that two modelling assumptions conflict: `bh_at_cutoff` (bhThreshold = Λ) versus applying the 4D Einstein formula r_s = 2M/M_P² at r = 1/Λ. Algebra gives M_Λ/Λ = N/2 for any N; the hypothesis only sets how big that number is.
  - The physics is also wrong. 1/Λ is exactly the length where Dvali says semiclassical Einstein gravity stops working, so a 4D-GR black hole of that size is not a meaningful object inside the hypothesis. The "ship-mass" figure is a known artefact of that misuse, not a prediction.
- **NOVELTY.** This is standard species-bound material:
  - Dvali (0806.3801) states that black holes lighter than √N·M_P must be non-Einsteinian when N species exist. That is the Result's M_Λ ~ √N·M_P/2 up to a factor of 2. With N = 10³², √N·M_P ≈ 1.2×10³⁵ GeV ≈ 2×10⁸ kg, the same number.
  - Dvali, Gomez and Lüst (1206.2365) give L_species = √N·L_P as the size of the lightest quantum black hole. In this literature, TeV "micro black holes" are quantum objects, not Einsteinian ones.
  - So the Result restates a known point and adds a numerical example. My search: "Dvali black hole species bound smallest black hole mass sqrt(N) M_P size sqrt(N) Planck length".
- **Verdict:** not worth keeping.

Sources:
- [Dvali: Nature of Microscopic Black Holes and Gravity in Theories with Particle Species (0806.3801)](https://ar5iv.labs.arxiv.org/html/0806.3801)
- [Dvali, Gomez, Lüst: Black hole quantum mechanics and the species scale (1206.2365)](https://ar5iv.arxiv.org/html/1206.2365)
- [Dvali (0706.2050)](https://www.arxiv.org/abs/0706.2050)
- [Dvali and Redi (0710.4344)](https://web3.arxiv.org/abs/0710.4344)
- [0912.3167](https://ar5iv.arxiv.org/html/0912.3167)
