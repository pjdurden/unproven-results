# An antistar forces the Milky Way's gamma-ray budget to reach 2fṀc²

- Hypothesis: #63 Antistars exist in our galaxy ([file](../../hypotheses/063-antistars-exist-in-our-galaxy.md), [Lean](../../formal/H063.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [063-an-antistar-forces-the-milky-way-s-gamma-ray-budget-to-reach-try1.lean](063-an-antistar-forces-the-milky-way-s-gamma-ray-budget-to-reach-try1.lean)

## Result
At least one source inside the Milky Way converts accreted matter into gamma rays at the full annihilation rate, L_γ = 2·f·Ṁ·c². The total annihilation gamma-ray luminosity of all sources within the galactic radius is therefore at least 2·f·Ṁ·c², where Ṁ is that source's accretion rate. So if that source accretes any interstellar gas (Ṁ > 0), the galaxy as a whole must give off a nonzero annihilation gamma-ray glow. Ṁ alone sets the size of that glow, and no other astrophysical detail enters.

## How it follows from the hypothesis
1. The hypothesis gives a source s inside the Milky Way with negative baryon number, so s is an antistar.
2. The annihilation law has a branch for negative baryon number. On that branch, the luminosity of s is exactly L_γ(s) = 2·f·Ṁ_s·c².
3. Every source has nonnegative gamma luminosity. On the antistar branch this holds because f > 0, Ṁ ≥ 0 and c² ≥ 0. On the ordinary-star branch the luminosity is 0.
4. The Milky Way total is a sum over all sources, and a source counts only if it lies within the galactic radius. Every term is nonnegative (step 3), and s is one of the counted sources. In a sum with no negative terms, one term is at most the whole sum, so the total is at least L_γ(s) = 2·f·Ṁ_s·c².

## Why the hypothesis is needed
Take a world with one ordinary star at the galactic centre that accretes 1 kg/s. Its baryon number is positive, so the annihilation law sets its luminosity to 0. For the Result to hold, some Milky Way source would need 0 = 2·1·1·c², which is false. So without an antistar the Result fails. It can only come from the antimatter branch, and the hypothesis is what puts a source on that branch.

```lean
/-- Total annihilation gamma-ray luminosity of all sources inside the Milky Way (W). -/
def mwGammaLum (w : World) : ℝ :=
  ∑ t : Fin w.nSrc, if ‖w.pos t‖ ≤ w.galRadius then w.gammaLum t else 0

def Result (w : World) : Prop :=
  ∃ s : Fin w.nSrc, w.inMilkyWay s ∧
    w.gammaLum s = 2 * w.gammaFrac * w.accretion s * lightSpeed ^ 2 ∧
    2 * w.gammaFrac * w.accretion s * lightSpeed ^ 2 ≤ mwGammaLum w
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English overstates what Result says. Result only says that some Milky Way source s has gammaLum s = 2fṀ_s c², and that this value is at most the Milky Way total. It never says s is an antistar.
  - An ordinary star with Ṁ = 0 satisfies Result, because 0 = 2f·0·c². So the "Why the hypothesis is needed" counterexample proves less than it claims: it only fails because it picks Ṁ = 1 kg/s.
  - The title "An antistar forces the Milky Way's gamma-ray budget to reach 2fṀc²" and the claim about a nonzero glow are not in Result. If Ṁ = 0, the bound is 0 ≤ total, which is trivially true.
- **FROM_WILD:** The content comes entirely from the modelling axiom `annihilation`, which defines L_γ = 2fṀc² on the antistar branch. On top of that it uses only the fact that one nonnegative term of a sum is at most the sum.
  - The hypothesis is used once, only to choose the `if` branch. The wild part (an antimatter domain surviving) plays no role: `eta` and `inherit` are never needed.
  - Result is just the definition put in by hand, plus "one term ≤ a sum of nonnegative terms". It is also satisfied in worlds with no antistar.
- **NOVELTY:** Gamma rays from an antistar accreting interstellar gas (Bondi–Hoyle accretion, L ∝ Ṁc²) is the standard premise of the antistar searches. Dupourqué, Tibaldo & von Ballmoos (2021) used exactly this to set limits from 14 Fermi-LAT candidates. Earlier reviews also use annihilation gamma rays to constrain antimatter.
  - Search: "antistar accretion annihilation gamma-ray luminosity interstellar medium Fermi antistar candidates Dupourque".
  - URLs: https://arxiv.org/abs/2103.10073 ; https://arxiv.org/pdf/1401.7258 ; https://arxiv.org/abs/2106.11203v1 ; https://physicsworld.com/?p=94541 ; https://physics.aps.org/articles/pdf/10.1103/Physics.14.s50
- **Verdict:** Not worth keeping. Result is a restatement of a modelling axiom, the English overclaims, and the physics is already in the literature.
