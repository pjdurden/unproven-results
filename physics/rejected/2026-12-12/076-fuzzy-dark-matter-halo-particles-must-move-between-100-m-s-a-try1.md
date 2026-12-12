# Fuzzy dark matter halo particles must move between 100 m/s and 1% of light speed

- Hypothesis: #76 Dark matter is a galaxy-sized quantum wave ([file](../../hypotheses/076-dark-matter-is-a-galaxy-sized-quantum-wave.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [076-fuzzy-dark-matter-halo-particles-must-move-between-100-m-s-a-try1.lean](076-fuzzy-dark-matter-halo-particles-must-move-between-100-m-s-a-try1.lean)

## Result
Suppose all of dark matter is a boson with mass between 1e-22 and 1e-20 eV, and its de Broglie wavelength in halos is between 0.1 and 10 kpc. Then the typical halo speed v of these particles is fixed to a narrow window:

100 m/s ≤ v ≤ c/100.

So the halo is non-relativistic. That is surprising, because the model only assumes v < c. The hypothesis also forces v to be at least 100 m/s, so the particles cannot be nearly at rest. The real bounds are about 115 m/s and 1.2e6 m/s. The Lean statement rounds them outward.

## How it follows from the hypothesis
1. Write K = 2πħc². By definition, λ = K / (m·eV·v), and the denominator m·eV·v is positive.
2. Clear the denominator in the lower wavelength bound kpc/10 ≤ λ. This gives (kpc/10)·eV·(m v) ≤ K.
3. Clear the denominator in the upper wavelength bound λ ≤ 10 kpc. This gives K ≤ 10·kpc·eV·(m v).
4. Multiply the mass window by v > 0. This gives 1e-22·v ≤ m v ≤ 1e-20·v.
5. Upper speed bound: combine step 2 with m v ≥ 1e-22·v, and use π ≤ 4. This gives 4.94e-23·v ≤ K ≤ 7.6e-17, so v ≤ 1.6e6 m/s, which is below c/100 ≈ 3.0e6 m/s.
6. Lower speed bound: combine step 3 with m v ≤ 1e-20·v, and use π > 3. This gives 5.69e-17 ≤ K ≤ 4.94e-19·v, so v ≥ 115 m/s ≥ 100 m/s.

## Why the hypothesis is needed
The World structure itself allows any halo speed below c, with any mass. A World with a 1 eV particle and v = 1e8 m/s (a third of light speed) passes all the sanity conditions but breaks v ≤ c/100. The speed window comes only from putting the ultralight mass range together with the kiloparsec wavelength.

```lean
/-- The halo particles are non-relativistic but not at rest:
    100 m/s ≤ v ≤ c/100. -/
def Result (w : World) : Prop :=
  100 ≤ w.vHalo ∧ w.vHalo ≤ cLight / 100
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The headline ("100 m/s ≤ v ≤ c/100") matches Result. The English goes further, though, and part of the extra is wrong. It says the "real bounds are about 115 m/s and 1.2e6 m/s". Using the exact π, the bounds are v_max = 2πħc²/(0.1 kpc·eV·1e-22) ≈ 1.20e6 m/s and v_min = 2πħc²/(10 kpc·eV·1e-20) ≈ 120 m/s. The 115 figure only comes from the loose bound π > 3, so it is not the real bound. Step 5 also gives 1.6e6, which disagrees with the 1.2e6 quoted earlier. Calling the result "surprising" also adds a claim Result doesn't make.
- **FROM_WILD:** The result doesn't depend on the wild part. It is just λ = 2πħ/(mv) solved for v, with a range of m and a range of λ put in, which is algebra on the model's own definition plus input numbers. The wild content, that dark matter is a boson (`Even twiceSpin`) and makes up all of it (`fraction = 1`), is never used, so it is decorative. The only things used are the numeric mass window and the kpc wavelength window, and both were picked as inputs. Getting a speed out of a mass and a wavelength is circular. In the fuzzy dark matter literature the halo speed (~10–250 km/s, set by the virial speed) is the input, and the kpc wavelength is what comes out. The proof runs that standard estimate backwards. "Non-relativistic" comes straight from these chosen numbers, not from physics. The bounds are also loose (they span four orders of magnitude) and carry no physical information.
- **NOVELTY:** This is the textbook scaling λ/2π = ħ/(mv) ≈ 1.92 kpc·(1e-22 eV/m)·(10 km/s / v), from Hui et al. 2017 and repeated in many later papers. I found no non-trivial new content. Searched: "fuzzy dark matter de Broglie wavelength 1.92 kpc (10^-22 eV/m)(10 km/s / v)".
- **Verdict:** Not worth keeping. It is a rearranged definition, and the wild hypothesis plays no real part.

Sources:
- [Hui, Ostriker, Tremaine, Witten 2017, Ultralight scalars as cosmological dark matter (arXiv:1610.08297)](https://arxiv.org/pdf/1610.08297)
- [Dark matters on the scale of galaxies (arXiv:2007.15539)](https://arxiv.org/pdf/2007.15539)
- [Gravitational wave lensing: probing Fuzzy Dark Matter with LISA (arXiv:2502.10758)](https://arxiv.org/pdf/2502.10758)
- [COZMIC I (arXiv:2410.03635)](https://arxiv.org/pdf/2410.03635)
- [arXiv:2510.12848](https://www.arxiv.org/pdf/2510.12848)
- [Cosmological Simulation for Fuzzy Dark Matter Model (arXiv:1809.09848)](https://arxiv.org/pdf/1809.09848)
