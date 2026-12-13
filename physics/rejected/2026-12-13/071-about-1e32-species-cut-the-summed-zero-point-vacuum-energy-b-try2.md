# About 1e32 species cut the summed zero-point vacuum energy by at least 31 orders of magnitude, but it still exceeds the observed dark energy by more than 87 orders

- Hypothesis: #71 10^32 particle species weaken gravity ([file](../../hypotheses/071-10-32-particle-species-weaken-gravity.md), [Lean](../../formal/H071.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [071-about-1e32-species-cut-the-summed-zero-point-vacuum-energy-b-try2.lean](071-about-1e32-species-cut-the-summed-zero-point-vacuum-energy-b-try2.lean)

## Result

Each species that couples to gravity contributes a zero-point vacuum energy density of about Λ^4/(16π^2), with its modes cut off at the quantum-gravity scale Λ. Summed over all N species, the total is ρ_vac = N Λ^4/(16π^2). The usual single-species estimate, cut off at the Planck mass, is ρ_Pl = M_P^4/(16π^2). Fermion and boson contributions are added with no cancellation.

If roughly 10^32 species exist, two things follow:

1. ρ_vac ≤ 10^-31 ρ_Pl. Adding 10^32 hidden species lowers the total vacuum energy by at least 31 orders of magnitude compared with the one-species Planck estimate. It does not raise it.
2. ρ_vac > 10^87 ρ_DE, where ρ_DE = 3·10^-47 GeV^4 is the observed dark energy density. So the cosmological constant problem remains, with a mismatch of more than 87 orders of magnitude.

## How it follows from the hypothesis

1. Squaring the species bound Λ^2 N = M_P^2 gives (N Λ^4)·N = M_P^4 (lemma `key`). So the total vacuum energy N Λ^4 equals M_P^4/N. More species lower the cutoff, and the cutoff enters to the fourth power while N enters only linearly.
2. Lower edge of the claim, N ≥ 10^31: multiply by N Λ^4 ≥ 0 and use step 1 to get N Λ^4 · 10^31 ≤ M_P^4. So N Λ^4 ≤ M_P^4/10^31. Dividing by 16π^2 > 0 gives ρ_vac ≤ ρ_Pl/10^31.
3. Upper edge of the claim, N ≤ 10^33: the same multiplication gives M_P^4 ≤ N Λ^4 · 10^33.
4. With M_P = 1.22·10^19 GeV, M_P^4 ≥ 2·10^76 GeV^4. Step 3 then gives N Λ^4 ≥ 2·10^43 GeV^4.
5. Since π ≤ 4, we have 16π^2 ≤ 256. So 10^87 ρ_DE · 16π^2 = 3·10^40 · 16π^2 ≤ 7.68·10^42 < 2·10^43 ≤ N Λ^4. Dividing by 16π^2 gives ρ_vac > 10^87 ρ_DE.

## Why the hypothesis is needed

With N = 1, the species bound gives Λ = M_P, so ρ_vac = ρ_Pl. Since ρ_Pl > ρ_Pl/10^31, the first part of the Result fails (`needs`, using `mkWorld 1`). The 31-order suppression comes entirely from the hypothesized number of species, N ≥ 10^31.

The second part depends on the other edge of the claim. With far more species, for example N = 10^200, the cutoff would fall so low that ρ_vac drops below the observed dark energy density. The claim's upper bound N ≤ 10^33 is what keeps the cosmological constant problem in place.

```lean
/-- Summed zero-point vacuum energy of all species, each cut off at `Λ`, in GeV^4. -/
def vacEnergy (w : World) : ℝ :=
  (w.numSpecies : ℝ) * w.cutoff ^ 4 / (16 * Real.pi ^ 2)

/-- Naive single-species vacuum energy cut off at the Planck mass, in GeV^4. -/
def planckVacEnergy (w : World) : ℝ :=
  w.planckMass ^ 4 / (16 * Real.pi ^ 2)

/-- Observed dark energy density, about 3e-47 GeV^4. -/
def darkEnergy : ℝ := 3 / 10 ^ 47

/-- Species suppress the vacuum energy by at least 31 orders of magnitude,
yet it still exceeds the observed dark energy by more than 87 orders. -/
def Result (w : World) : Prop :=
  vacEnergy w ≤ planckVacEnergy w / 10 ^ 31 ∧ 10 ^ 87 * darkEnergy < vacEnergy w
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim and `Result` say the same thing: ρ_vac ≤ ρ_Pl/10^31, and 10^87·ρ_DE < ρ_vac. The English adds no extra claim. The dark-energy value of 3·10^-47 GeV^4 is about right (observed ≈ 2.5–2.8·10^-47 GeV^4). One weakness in the framing: the 10^31 "suppression" is measured against a single species cut off at the Planck mass. Nobody uses that as a baseline when there are N species, so the headline comparison is a straw man.
- **FROM_WILD = NO.** The modelling assumption (the species bound) alone gives ρ_vac = N Λ^4/(16π²) = M_P^4/(16π² N). That is one line of algebra, and the Result is that formula evaluated at N between 10^31 and 10^33. The hypothesis does nothing except supply a number. This counts as an instantiated or special-case use: substituting N into 1/N, not deriving anything from the claim that there are about 10^32 species. Both parts are also very loose. Part 1 holds for any N ≥ 10^31. Part 2 (more than 87 orders above ρ_DE) holds for any N up to about 10^36 or more, since M_P^4/(16π² N) > 3·10^40 GeV^4 for N ≲ 10^35.5, so the upper edge of the claim isn't really needed either. The physics content is "N Λ^4 = M_P² Λ² ≈ (TeV·M_P)² ≈ 10^44 GeV^4 ≫ ρ_DE". In other words, lowering the gravity cutoff to a TeV with many species does not solve the cosmological constant problem. That point is standard and adds no new physics.
- **NOVELTY = KNOWN.** That the species bound fixes the vacuum energy (N Λ^4 ~ M_P² Λ²) and that this still leaves the cosmological constant problem has been discussed in the large-N species literature (Dvali; Dvali–Redi; Dvali–Gómez; Horvat's commentary). It is also an immediate consequence of the bound. My search did not find the exact numbers "31 orders / 87 orders" in print. They are just arithmetic on known relations, so I'm not counting them as new. I ran one standard search: "Dvali species bound vacuum energy N Λ^4 cosmological constant problem large number of species".
- **Verdict:** not worth keeping. It's a trivial substitution into the modelling assumption, with a misleading comparison baseline and a conclusion that is already known.

Sources:
- [Dvali, arXiv:0706.2050](https://www.arxiv.org/abs/0706.2050)
- [Dvali et al., "Power of Black Hole Physics: Seeing through the Vacuum Landscape", arXiv:0801.1287](https://arxiv.org/pdf/0801.1287)
- [Dvali–Gómez, "Effective field theory, large number of particle species, and holography", arXiv:0812.2768](https://ar5iv.labs.arxiv.org/html/0812.2768)
- [Dvali, "Quantum Gravity in Species Regime", arXiv:2103.15668](https://ar5iv.labs.arxiv.org/html/2103.15668)
- [Dvali–Gómez–Zell, Corfu 2016 proceedings, PoS 292/094](https://pos.sissa.it/292/094)
