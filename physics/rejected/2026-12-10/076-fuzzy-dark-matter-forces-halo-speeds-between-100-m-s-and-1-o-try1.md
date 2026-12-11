# Fuzzy dark matter forces halo speeds between 100 m/s and 1% of the speed of light

- Hypothesis: #76 Dark matter is a galaxy-sized quantum wave ([file](../../hypotheses/076-dark-matter-is-a-galaxy-sized-quantum-wave.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [076-fuzzy-dark-matter-forces-halo-speeds-between-100-m-s-and-1-o-try1.lean](076-fuzzy-dark-matter-forces-halo-speeds-between-100-m-s-and-1-o-try1.lean)

## Result
In any world satisfying the hypothesis, the typical speed of dark-matter particles in galactic halos must lie between 100 m/s and 1% of the speed of light.

The upper bound means halo dark matter is necessarily non-relativistic. So the non-relativistic de Broglie formula used to state the hypothesis is consistent with itself. The lower bound means halos cannot be arbitrarily cold. Observed galactic velocities, around 10⁵ m/s, fall inside this window.

## How it follows from the hypothesis
1. From the hypothesis, take the mass bounds 1e-22 ≤ m ≤ 1e-20 (in eV) and the wavelength bounds kpc/10 ≤ λ ≤ 10 kpc, where λ = 2πħc² / (m·eV·v).
2. The quantity m·eV·v is positive. Clearing the denominator in the lower wavelength bound gives (kpc/10)·eV·(m v) ≤ 2πħc².
3. **Upper bound.** Suppose 100 v > c. Using m ≥ 1e-22, we get m v > 1e-22·c/100. Multiplying by kpc·eV/10 gives a number of about 1.48e-16 J·m. That is larger than 8ħc² ≈ 7.6e-17. Since π ≤ 4, 8ħc² is at least 2πħc². This contradicts step 2.
4. **Lower bound.** Clearing the denominator in the upper wavelength bound gives 2πħc² ≤ 10·kpc·eV·(m v).
5. Suppose v < 100 m/s. Using m ≤ 1e-20, we get m v < 1e-18, so the right side of step 4 is below about 4.94e-17. Since π ≥ 3, the left side is at least 6ħc² ≈ 5.69e-17. That is a contradiction.

## Why the hypothesis is needed
The fields of `World` only require 0 < v < c. A world with v = 1 m/s and any mass is a valid model, but it breaks the lower bound. The speed window comes only from combining the claimed mass range with a de Broglie wavelength on the kiloparsec scale.

```lean
/-- Halo dark-matter speed is at least 100 m/s and at most 1% of the speed of light. -/
def Result (w : World) : Prop :=
  100 ≤ w.vHalo ∧ 100 * w.vHalo ≤ cLight
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **MATCH.** The headline, "100 m/s ≤ v ≤ c/100", is exactly what `Result` says (`100 ≤ vHalo ∧ 100·vHalo ≤ c`). The extra prose goes beyond the theorem, though. "Necessarily non-relativistic" and "the formula is consistent with itself" are interpretation. The statement that observed speeds of about 10⁵ m/s fall in the window is an outside fact the theorem doesn't touch. The formal content matches, so I'm calling it YES, but that commentary should be cut.

**FROM_WILD.** The result is only the de Broglie relation run backwards with the ranges the hypothesis sets. λ = 2πħc²/(m·eV·v), so v = 2πħc²/(m·eV·λ). Putting in m ∈ [1e-22, 1e-20] eV and λ ∈ [0.1, 10] kpc gives roughly v ∈ [1.2e2, 1.2e6] m/s, which sits inside the stated [100, 3e6] window. It is a numerical bound obtained by interval arithmetic on two numbers the hypothesis fixes by hand. Nothing in it uses the physics of fuzzy dark matter (soliton cores, quantum pressure, wave interference, suppression of small halos). Two of the hypothesis's conjuncts aren't used at all: integer spin and fraction = 1. So the boson / all-of-dark-matter claim plays no part. Any particle with those numbers would give the same window, whatever its spin. Physically, the halo speed is set by gravity, not by the dark-matter mass. Here "wavelength is kpc" was assumed, so the inference runs backwards. This is a restatement of the hypothesis's own numbers, not a consequence of it.

**NOVELTY.** The scaling λ ≈ 0.48 kpc·(1e-22 eV/m)·(250 km/s/v) is standard. It appears in the original paper (HOTW 2016) and in Hui's 2021 review. Inverting it for v is trivial and not new.

**Verdict:** not worth keeping.

Sources:
- [Hui, Ostriker, Tremaine, Witten, arXiv:1610.08297](https://arxiv.org/abs/1610.08297v2)
- [ar5iv version](https://ar5iv.arxiv.org/html/1610.08297)
- [Hui 2021 review, arXiv:2101.11735](https://arxiv.org/pdf/2101.11735.pdf)
- [Princeton record](https://collaborate.princeton.edu/en/publications/ultralight-scalars-as-cosmological-dark-matter/)
