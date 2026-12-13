# If the ~1e32 species are Kaluza-Klein modes, one extra dimension would be larger than 1 AU, and two would each span 0.1 mm to 2 cm

- Hypothesis: #71 10^32 particle species weaken gravity ([file](../../hypotheses/071-10-32-particle-species-weaken-gravity.md), [Lean](../../formal/H071.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [071-if-the-1e32-species-are-kaluza-klein-modes-one-extra-dimensi-try3.lean](071-if-the-1e32-species-are-kaluza-klein-modes-one-extra-dimensi-try3.lean)

## Result

Suppose the gravitationally coupled species are the Kaluza-Klein (KK) graviton tower of n flat compact extra dimensions of common radius R. Then the number of modes below the cutoff Λ is about (RΛ)^n, ignoring order-one factors. Setting this equal to N gives:
- n = 1: R₁ = N/Λ
- n = 2: R₂ = √N/Λ

Convert to metres with ħc = 1.973·10^-16 GeV·m. If the hypothesis holds, then:

1. R₁ > 1.5·10^11 m. A single extra dimension would be larger than the Earth's orbit.
2. 10^-4 m < R₂ < 2·10^-2 m. Two extra dimensions would each be between 0.1 mm and 2 cm.

Torsion-balance tests find Newton's inverse-square law intact down to tens of microns. Planetary orbits rule out the one-dimension case. So these radii mean the 1e32 species cannot be the KK tower of one or two flat extra dimensions.

## How it follows from the hypothesis

1. **Key relation.** The species bound with M_P = 1.22·10^19 gives (Λ√N)² = M_P². Both sides are positive, so Λ√N = M_P (lemma `key`).
2. **Two dimensions.** From step 1, R₂ = √N/Λ = N/M_P, shown with a linear combination of `key` and (√N)² = N.
3. **One dimension.** From step 1, R₁ = N/Λ = N√N/M_P.
4. **Lower bound on √N.** N ≥ 10^31 ≥ (3·10^15)², and square roots preserve order, so √N ≥ 3·10^15. Then N√N ≥ 10^31 · 3·10^15 = 3·10^46.
5. **Arithmetic.**
   - R₁ħc ≥ 3·10^46 · 1.973·10^-16 / 1.22·10^19 ≈ 4.9·10^11 m.
   - R₂ħc = N · 1.617·10^-35 m. This lies between 1.6·10^-4 m (from N ≥ 10^31) and 1.6·10^-2 m (from N ≤ 10^33).

## Why the hypothesis is needed

With N = 1 (the world `mkWorld 1`), Λ is the Planck mass and R₁ = 1/M_P, about 10^-35 m, so the first clause fails. The two ends of the hypothesis do separate jobs:
- The lower bound N ≥ 10^31 forces the radii up to macroscopic size (clause 1 and the lower half of clause 2).
- The upper bound N ≤ 10^33 keeps R₂ below 2 cm (the upper half of clause 2).

```lean
/-- ħc in GeV·m, converting GeV^-1 to metres. -/
def hbarc : ℝ := 1973 / 10 ^ 19

/-- Radius (GeV^-1) of one flat extra dimension whose KK tower below the cutoff
has `N` modes: `R Λ = N`. -/
def radiusOne (w : World) : ℝ := (w.numSpecies : ℝ) / w.cutoff

/-- Radius (GeV^-1) of two flat extra dimensions whose KK tower below the cutoff
has `N` modes: `(R Λ)^2 = N`. -/
def radiusTwo (w : World) : ℝ := Real.sqrt (w.numSpecies : ℝ) / w.cutoff

/-- One extra dimension would exceed 1.5e11 m; two would each lie between
0.1 mm and 2 cm. -/
def Result (w : World) : Prop :=
  15 * 10 ^ 10 < radiusOne w * hbarc ∧
  1 / 10 ^ 4 < radiusTwo w * hbarc ∧
  radiusTwo w * hbarc < 2 / 100
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The headline claim matches Result. 1.5·10^11 m is about 1 AU, and 10^-4 m to 2·10^-2 m is 0.1 mm to 2 cm. The "KK-mode" reading comes in only through the definitions `radiusOne` and `radiusTwo`, which is fair. The prose goes further than Result in one place: it says these radii "mean the 1e32 species cannot be the KK tower of one or two flat extra dimensions." That needs torsion-balance and planetary data, and Result does not formalize either. I treat it as commentary, not as part of the claim.
- **FROM_WILD.** The hypothesis is used numerically, but Result is essentially a restatement of it in different units. With the species bound and the chosen definitions, R₂ħc = N·(ħc/M_P) ≈ N·1.6·10^-35 m. So clause 2 is just "10^31 ≤ N ≤ 10^33" multiplied by a constant. R₁ = N^{3/2}/M_P is the same kind of monotone rescaling. The physics comes from the modelling choices: the count of modes below the cutoff is about (RΛ)^n, and the species bound is assumed. The wild content, N ≈ 10^32, is only pushed through a fixed formula. Nothing new about the world follows beyond what the hypothesis already says. It is also the same thing as the standard TeV-gravity setup: N ≈ 10^32 is equivalent to M_* ≈ 1 TeV, and the ADD relation M_P² = M_*^{2+n}Rⁿ then gives the radii. So Result is a special case of known ADD arithmetic, not a consequence that depends on the species idea.
- **NOVELTY.** This is textbook ADD (Arkani-Hamed, Dimopoulos and Dvali, 1998, hep-ph/9803315). It is well known that with M_* around a TeV, n=1 gives a solar-system-size dimension and is excluded, while n=2 gives about a millimetre. Dvali's own papers say outright that the ADD volume in fundamental Planck units is about 10^32, which equals the number of KK graviton species. The search turned up:
  - [arXiv 2206.00034](https://arxiv.org/pdf/2206.00034): "M_f ~ TeV requires … volume … ~10^32 … measures the number of Kaluza-Klein species"
  - [arXiv 2312.13278](https://arxiv.org/pdf/2312.13278): N_KK = M_f^N V_N
  - [hep-th/0606194](https://arxiv.org/pdf/hep-th/0606194) and its [ar5iv version](https://ar5iv.arxiv.org/html/hep-th/0606194): ADD with one extra dimension is excluded, and dimensions can be as large as a millimetre
  - [hep-ph/0205106](https://arxiv.org/pdf/hep-ph/0205106): (ER)^δ accessible KK modes
  - [hep-ph/0510418](https://arxiv.org/pdf/hep-ph/0510418)
- **Verdict.** Not worth keeping. It is a correct unit conversion of a long-known result.
