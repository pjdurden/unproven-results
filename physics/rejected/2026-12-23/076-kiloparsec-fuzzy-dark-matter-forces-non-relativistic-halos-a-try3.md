# Kiloparsec fuzzy dark matter forces non-relativistic halos and a field coherence time over 30,000 years

- Hypothesis: #76 Dark matter is a galaxy-sized quantum wave ([file](../../hypotheses/076-dark-matter-is-a-galaxy-sized-quantum-wave.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [076-kiloparsec-fuzzy-dark-matter-forces-non-relativistic-halos-a-try3.lean](076-kiloparsec-fuzzy-dark-matter-forces-non-relativistic-halos-a-try3.lean)

## Result
Take any world where the hypothesis holds. Then two things follow.

1. The typical speed of dark-matter particles in galactic halos is at most 1% of the speed of light.
2. The coherence time τ = λ/v of the halo wave is at least 10^12 seconds, about 31,700 years. Here λ is the de Broglie wavelength and v the halo speed. τ is the time over which the field at a fixed point keeps its phase and amplitude before the interference granules reshuffle.

The hypothesis never limits the halo speed v. The point is that v cancels out. Because λ = h/(m v), the coherence time is τ = λ/v = m λ²/h, so it depends only on the mass and the wavelength. Both of those are bounded below by the hypothesis. The same relation, read as v = h/(m λ), gives an upper bound on the speed. The exact bounds are about 1.2e6 m/s (0.4% of c) and about 2.6e12 s. A consequence is that any experiment on human timescales sees the dark-matter field as a single coherent, slowly varying wave, not as separate particles arriving at random.

## How it follows from the hypothesis
1. From the definition, λ · (m · eV · v) = K, where K = 2πħc². This is lemma `deBroglie_mul`. Rearranged, it reads v · (m · eV · λ) = K.
2. Since π ≤ 4, K ≤ 8ħc² (lemma `K_le`).
3. The hypothesis gives m ≥ 1e-22 eV and λ ≥ kpc/10. So m · eV · λ ≥ A, where A = 1e-22 · eV · kpc/10 > 0.
4. Speed: v · A ≤ v · (m eV λ) = K ≤ 8ħc². So v ≤ 8ħc²/A. Working out the numbers shows 8ħc²/A ≤ c/100.
5. Coherence: to show τ = λ/v ≥ 1e12, it is enough to show 1e12 · v ≤ λ. Multiply both sides by B = m eV λ > 0:
   - the left side becomes 1e12 · v · B = 1e12 · K ≤ 1e12 · 8ħc²;
   - working out the numbers, that is at most (kpc/10) · A;
   - by steps 3 and the wavelength bound, (kpc/10) · A ≤ λ · B.
   Dividing by B gives the claim.

## Why the hypothesis is needed
The hypothesis does not constrain v directly, and the World structure only requires v < c. Take a world with v = 2e8 m/s and a 1 eV particle. Its halo speed is 67% of c, so the speed bound fails, and its coherence time is under a nanosecond. Both bounds come only from combining the ultralight mass window with the kiloparsec wavelength through λ = h/(m v). A heavier particle, or a wavelength that is not on galactic scales, breaks them. The Lean witness is `needs`.

```lean
/-- Coherence time of the halo wave: one de Broglie wavelength divided by
    the halo speed (seconds). -/
def coherenceTime (w : World) : ℝ := deBroglie w / w.vHalo

/-- Halos are non-relativistic (speed at most 1% of c) and the dark-matter
    field stays coherent for at least 1e12 seconds. -/
def Result (w : World) : Prop :=
  w.vHalo ≤ cLight / 100 ∧ (1e12 : ℝ) ≤ coherenceTime w
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH.** The two claimed statements line up with `Result`: vHalo ≤ c/100, and coherenceTime = λ/v ≥ 1e12 s. 1e12 s is about 31,700 years, which matches the "over 30,000 years" in the title. I re-did the arithmetic for the "exact bounds" and it holds:
- K = 2πħc² ≈ 5.96e-17.
- A = 1e-22 · eV · kpc/10 ≈ 4.94e-23.
- v ≤ K/A ≈ 1.2e6 m/s.
- τ ≥ A·(kpc/10)/K ≈ 2.6e12 s.

Some of the prose goes beyond `Result`: "phase and amplitude kept", and "any experiment on human timescales sees a single coherent wave". That is interpretation Lean never touches. I'm letting it pass as commentary, but it's borderline.

**FROM_WILD.** This is a rearrangement of the definition. The physics never enters.
- `deBroglie` is defined as 2πħc²/(m·eV·v). Once you fix bounds on m and λ, v = h/(mλ) and τ = λ/v = mλ²/h follow at once. Both bounds are algebra applied to the numeric windows the hypothesis gives.
- The wild content plays no role. Bosonic spin (`Even twiceSpin`), `fraction = 1`, and the idea that dark matter behaves as a quantum wave are never used. What's left is a statement about any particle species with m ≥ 1e-22 eV and λ ≥ 0.1 kpc.
- The speed result is circular. The usual way to get a kpc wavelength is to plug the observed halo speed (~100 km/s) into λ = h/(mv). Turning that back into "the halo is non-relativistic" just recovers the input.
- The Lean `needs` witness only shows that the numeric windows matter. It doesn't show that the wild physics matters.

This is a restatement or special case of the hypothesis's own numbers.

**NOVELTY.** The granule crossing or coherence time τ = λ_dB/Δv = 2πħ/(mΔv²) is standard in the fuzzy dark matter literature:
- Hui, Ostriker, Tremaine & Witten 2016, [arXiv:1610.08297](https://arxiv.org/abs/1610.08297), on quasiparticle granules.
- The ultralight dark matter review [arXiv:2507.00705](https://arxiv.org/pdf/2507.00705), which gives τ = λ_db/Δv explicitly.
- Several papers note granules persist far longer than any observation span: [arXiv:2307.10363](https://arxiv.org/pdf/2307.10363), [arXiv:2211.02565](https://pdf.arxiv.org/pdf/2211.02565), [arXiv:2609.21135](https://arxiv.org/pdf/2609.21135).
- Coherence time and coherence length are treated more rigorously in [arXiv:2408.04696](https://export.arxiv.org/pdf/2408.04696).

The literature's own typical value for m = 1e-22 eV and v ≈ 100 km/s is about 1e14 s, which already sits above the 1e12 bound claimed here.

Search run: "fuzzy dark matter coherence time de Broglie wavelength granules λ/v ultralight".

**Verdict:** not worth keeping. It's a correct but trivial unit conversion of the hypothesis's own numbers, and the result is already known.
