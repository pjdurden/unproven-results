# Wave dark matter at the kiloparsec scale implies halo particles move between 100 m/s and 1% of light speed

- Hypothesis: #76 Dark matter is a galaxy-sized quantum wave ([file](../../hypotheses/076-dark-matter-is-a-galaxy-sized-quantum-wave.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [076-wave-dark-matter-at-the-kiloparsec-scale-implies-halo-partic-try1.lean](076-wave-dark-matter-at-the-kiloparsec-scale-implies-halo-partic-try1.lean)

## Result
Suppose all dark matter is one boson with mass between 1e-22 and 1e-20 eV, and its de Broglie wavelength in halos is between 0.1 and 10 kpc. Then the typical speed v of the particles in a halo must satisfy

100 m/s ≤ v ≤ c/100.

The hypothesis assumes only that v < c. It never says the halo is non-relativistic. Yet together, the mass window and the wavelength window force the particles to be slower than 1% of light speed, which is roughly 3000 km/s. This also shows that using the non-relativistic de Broglie formula inside the hypothesis is self-consistent. On the other side, the particles cannot be nearly at rest: they must move faster than 100 m/s.

## How it follows from the hypothesis
1. Take the mass window 1e-22 ≤ m ≤ 1e-20 (in eV) and the wavelength window kpc/10 ≤ λ ≤ 10 kpc from the hypothesis, where λ = 2πħc²/(m·eV·v).
2. The denominator m·eV·v is positive, so both inequalities can be cleared of the fraction. This gives (kpc/10)·m·eV·v ≤ 2πħc² ≤ 10·kpc·m·eV·v.
3. Multiply the mass bounds by v > 0. This gives 1e-22·v ≤ m·v ≤ 1e-20·v.
4. Upper speed bound: substitute m·v ≥ 1e-22·v into the left inequality and use π ≤ 4. This gives v ≤ 8ħc²/(kpc/10 · 1e-22 · eV) ≈ 1.53e6 m/s, which is below c/100 ≈ 3.0e6 m/s.
5. Lower speed bound: substitute m·v ≤ 1e-20·v into the right inequality and use π > 3. This gives v ≥ 6ħc²/(10 kpc · 1e-20 · eV) ≈ 115 m/s, which is above 100 m/s.
6. Steps 4 and 5 are linear in v, m·v and π once the CODATA constants are inserted, so they close by arithmetic.

## Why the hypothesis is needed
A World is allowed to have any halo speed below c. Take a world with v = 1e8 m/s, about a third of light speed. It is a valid World, but its speed is far above c/100, so the Result fails for it. The speed bounds come only from combining the ultralight mass window with the kiloparsec wavelength window.

```lean
/-- Halo particles move faster than 100 m/s but slower than 1% of light speed. -/
def Result (w : World) : Prop :=
  100 ≤ w.vHalo ∧ w.vHalo ≤ cLight / 100
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English headline says 100 m/s ≤ v ≤ c/100. That is exactly what `Result` states. The extra remarks (the non-relativistic formula is "self-consistent", the speed is about 3000 km/s) are commentary, not new claims.
- **FROM_WILD.** The result does not depend on the speculative part of the hypothesis.
  - The proof only inverts a defining formula: λ = 2πħc²/(m·eV·v). It solves for v using the stated windows on m and λ.
  - The physical content is used only as a bounding box. The particle being a boson (`Even twiceSpin`) and making up all of dark matter (`fraction = 1`) are never used. "Dark matter is a quantum wave" adds nothing beyond a single algebraic relation between m, v and λ.
  - The same speed bounds follow for any particle with those m and λ windows, wave dark matter or not. That makes this arithmetic on the modelling definitions, not a consequence of fuzzy dark matter.
  - The claim that the hypothesis "never says the halo is non-relativistic" is empty. The hypothesis builds in the non-relativistic de Broglie formula itself, so getting v ≪ c back out is circular, not a check of consistency.
  - The two bounds are also very loose, about 115 m/s to 1.5e6 m/s, against real halo speeds of roughly 10 to 300 km/s.
- **NOVELTY.** This is the standard scaling, run backwards.
  - Hui et al. 2016 give λ/2π ≈ 1.92 kpc × (1e-22 eV/m) × (10 km/s / v).
  - Hui's 2021 review gives λ = 2π/(mv) ≈ 0.48 kpc at 250 km/s for m = 1e-22 eV.
  - Galactic halo speeds of about 10 to 300 km/s are textbook values. Turning the known λ(m, v) relation into a v window is routine.
- **Verdict:** not worth keeping. It is a trivial algebraic inversion of the hypothesis's own definitions, it ignores the wild part, and it is already known.

Sources:
- [arXiv:1610.08297 (Hui, Ostriker, Tremaine, Witten 2016)](https://arxiv.org/abs/1610.08297v2)
- [ar5iv version](https://ar5iv.arxiv.org/html/1610.08297)
- [Hui, Moriond 2017 slides](https://indico.in2p3.fr/event/13763/contributions/15238/attachments/12645/15528/2-_Moriond2017v1_LamHui.pdf)
- [Hui 2021 review, arXiv:2101.11735](https://arxiv.org/pdf/2101.11735.pdf)
