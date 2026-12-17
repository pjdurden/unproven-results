# If all dark matter is asteroid-mass black holes, no primordial black hole has a horizon smaller than 1e-12 cm or larger than 1e-4 cm

- Hypothesis: #77 All dark matter is asteroid-mass black holes ([file](../../hypotheses/077-all-dark-matter-is-asteroid-mass-black-holes.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [077-if-all-dark-matter-is-asteroid-mass-black-holes-no-primordia-try3.lean](077-if-all-dark-matter-is-asteroid-mass-black-holes-no-primordia-try3.lean)

## Result
In any world where the hypothesis holds, every primordial black hole has a horizon between 1e-12 cm and 1e-4 cm, apart from a set of zero mass density. Black holes outside that range carry exactly zero density. Two consequences follow:

- There are no primordial black holes larger than a micron. This rules out stellar-mass and planetary-mass PBHs, so LIGO-type merger black holes cannot be primordial, and neither can the objects behind a planetary-mass microlensing signal.
- There are no surviving primordial black holes with horizons below 1e-12 cm. Such holes would be light enough to be strong gamma-ray emitters today.

The result holds for every shape of the mass function, including any amount of spread inside the window.

## How it follows from the hypothesis
1. The Schwarzschild radius is linear in mass: r_s(M) = k M, where k = 2G/c² ≈ 1.485e-28 cm/g and k ≥ 0.
2. Numerical check: k · 1e17 ≈ 1.5e-11 ≥ 1e-12 and k · 1e23 ≈ 1.5e-5 ≤ 1e-4. So by monotonicity, every mass in [1e17, 1e23] g has a horizon in [1e-12, 1e-4] cm. In other words, the set of masses with a horizon outside that range lies entirely in the complement of the window.
3. The mass window is measurable, so the PBH density in the window plus the density outside it equals the total PBH density.
4. The hypothesis says the density in the window equals ρ_DM. The axiom that PBHs are part of the dark matter says the total is at most ρ_DM. So ρ_DM + (density outside the window) ≤ ρ_DM + 0.
5. ρ_DM is finite, so it can be cancelled. The density outside the window is therefore ≤ 0, which means it is exactly 0.
6. By monotonicity of the measure, the set from step 2 also has zero density.

## Why the hypothesis is needed
The model's own axioms allow a world where all the dark matter is in 1e30 g primordial black holes (about the mass of a brown dwarf). These holes survive Hawking evaporation, but each has a horizon of about 150 cm. In that world the set of oversized horizons carries all the PBH density, so Result fails. The conclusion depends on the hypothesis putting *all* of the dark matter in the window: the window must fill the entire budget that the axiom PBH ≤ DM allows, which leaves nothing for black holes of any other size.

```lean
open MeasureTheory

/-- No PBH has a horizon smaller than 1e-12 cm or larger than 1e-4 cm:
such holes carry zero mass density. -/
def Result (w : World) : Prop :=
  w.pbh {M : ℝ | schwarzschildRadius M < 1 / 10 ^ 12 ∨ 1 / 10 ^ 4 < schwarzschildRadius M} = 0
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** Result only says the PBH mass measure of the set {r_s < 1e-12 cm or r_s > 1e-4 cm} is zero. The English goes further in three ways:
  - **"No PBH has a horizon…"** In this model, PBHs are a density measure, so zero measure does not mean no individual black hole exists.
  - **LIGO and microlensing claims.** "LIGO merger black holes cannot be primordial" and "the planetary-mass microlensing objects cannot be PBHs" are not in Result. The model has no lensing, mergers, or object counts.
  - **Gamma-ray claim.** "Such holes would be … strong gamma-ray emitters" is not in Result either. Also, horizons below 1e-12 cm mean M below about 6.7e15 g, and that is almost entirely the range that `pbh_survive` already removes. This "consequence" is mostly decoration.
- **FROM_WILD.** The proof only uses the Hypothesis through "measure of the window = ρ_DM ≥ total measure", which gives "measure of the complement = 0". This is the hypothesis restated, not something that follows from it. The rest is converting mass to radius with the linear map r_s = (2G/c²)M, and the radius bounds are looser than the window (1.5e-11 to 1.5e-5 cm). Nothing physical is derived: Hawking lifetimes, lensing and stellar capture play no role. The "why the hypothesis is needed" counterexample just shows that "everything is in the window" is a real assumption. It doesn't show that Result depends on anything wild.
- **NOVELTY.** That asteroid-mass PBHs (1e17–1e23 g) have sub-micron horizons, roughly nuclear to atomic size, is textbook. Reviews quote the radius range directly:
  - [arXiv:2502.13332](https://arxiv.org/pdf/2502.13332) (PBH review) gives the radius range as "1e-3 Å to 0.1 Å". That upper value looks like a units slip: r_s at 1e23 g is about 0.15 µm.
  - [arXiv:2409.09081](https://arxiv.org/html/2409.09081v4) (Loeb) compares horizon sizes with nuclei and atoms.
  - [arXiv:1906.05950](https://arxiv.org/pdf/1906.05950) reanalyses the window and finds it still open for all of the dark matter.
  - [UNLV page](https://www.physics.unlv.edu/%7Ejeffery/astro/black_hole/black_hole_primordial.html) on primordial black holes.
- **Verdict.** Not worth keeping. It is a definitional restatement with an inflated English gloss.
