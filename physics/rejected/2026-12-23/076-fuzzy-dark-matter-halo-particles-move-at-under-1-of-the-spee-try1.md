# Fuzzy dark matter halo particles move at under 1% of the speed of light

- Hypothesis: #76 Dark matter is a galaxy-sized quantum wave ([file](../../hypotheses/076-dark-matter-is-a-galaxy-sized-quantum-wave.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [076-fuzzy-dark-matter-halo-particles-move-at-under-1-of-the-spee-try1.lean](076-fuzzy-dark-matter-halo-particles-move-at-under-1-of-the-spee-try1.lean)

## Result
Suppose all dark matter is a boson with mass between 1e-22 eV and 1e-20 eV, and its de Broglie wavelength in halos lies between 0.1 kpc and 10 kpc. Then the typical halo speed of the particles is at most c/100. The calculation gives about 1.5e6 m/s, or roughly 0.5% of c. So the claim is self-consistent: the non-relativistic formula λ = 2πħ/(mv) that defines the kiloparsec wavelength is valid in exactly the worlds the claim describes. The hypothesis forces halo dark matter to be cold. This is not put in by hand, because the World structure allows any speed below c.

## How it follows from the hypothesis
1. From the hypothesis, take the lower mass bound m ≥ 1e-22 eV and the lower wavelength bound λ ≥ kpc/10.
2. Write λ = 2πħc²/(m·eV·v). The denominator m·eV·v is positive, so λ ≥ kpc/10 becomes (kpc/10)·(m·eV·v) ≤ 2πħc².
3. The speed v is positive, so m ≥ 1e-22 gives 1e-22·v ≤ m·v.
4. Combine steps 2 and 3 with π ≤ 4. This gives 0.494e-22·v ≤ 8ħc² ≈ 7.58e-17, so v ≤ 1.53e6 m/s, which is below c/100 ≈ 3.0e6 m/s. Every step is linear in the atoms m·v, v and π, so it closes by linear arithmetic.

## Why the hypothesis is needed
Without the hypothesis, the World structure only requires 0 < v < c. A world with mass 1 eV and v = 1e8 m/s (one third of c) is a valid World, and its halo speed is far above c/100. The bound comes from the claim's light-mass window and kiloparsec-wavelength window acting together. A heavier particle, or a shorter wavelength, would allow faster halos.

```lean
/-- Halo dark-matter particles move at no more than one percent of the speed of light. -/
def Result (w : World) : Prop := w.vHalo ≤ cLight / 100
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH (NO):** The formal Result is only `vHalo ≤ cLight/100`, a non-strict bound. The English is stronger than that in three ways:
  - The title says "under 1%", which is a strict inequality.
  - It gives a specific figure, "about 1.5e6 m/s, roughly 0.5% of c", which Result does not state.
  - It concludes that "the hypothesis forces halo dark matter to be cold" and that the non-relativistic formula is "valid in exactly the worlds the claim describes". Neither is in Result. Nothing in the Lean shows that λ = 2πħ/(mv) is valid in these worlds. The formula is assumed in the definition of `deBroglie`, not derived.
- **FROM_WILD (NO):** The Result is just λ = h/(mv) solved for v: v ≤ 2πħc²/(m_min·eV·λ_min). The proof never uses the actually wild parts of the hypothesis, namely the integer spin (`Even twiceSpin`) and "all of dark matter" (`fraction = 1`). It uses only the lower bound on mass and the lower bound on wavelength, both of which are numeric windows the modeller wrote in. The argument is also circular. In the literature, the "kpc-scale wavelength" claim is produced by putting in v ~ 10–100 km/s for halos. Turning it back into a speed bound gets that input back out, which is a restatement, not a consequence. The bound would follow just as well for any particle at all given a mass floor and a wavelength floor. Nothing here involves "quantum mechanics ruling at galactic scales": no soliton cores and no suppression of small halos.
- **NOVELTY (KNOWN):** The standard scaling λ/2π = ħ/(mv) = 1.92 kpc × (1e-22 eV/m) × (10 km/s / v) is attributed to Hui et al. and quoted in follow-up papers. It makes clear that kpc wavelengths go with halo speeds of about 10–100 km/s, roughly 1e-4 c, which is far tighter than c/100. The Result is a weaker, purely arithmetic restatement of a textbook estimate. I searched "fuzzy dark matter de Broglie wavelength 1.92 kpc 1e-22 eV 10 km/s Hui Ostriker Tremaine Witten". Sources: [arXiv:1610.08297](https://arxiv.org/abs/1610.08297v2), [ar5iv version](https://ar5iv.labs.arxiv.org/html/1610.08297), [arXiv:2007.15539 (review quoting λ/2π = 1.92 kpc…)](https://arxiv.org/pdf/2007.15539), [arXiv:2410.03635 (COZMIC, same scaling)](https://arxiv.org/pdf/2410.03635).
- **Verdict:** Not worth keeping. This is a modelling-assumption sanity check (the speeds are self-consistently non-relativistic), dressed up as a physical consequence.
