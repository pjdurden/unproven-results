# Asteroid-mass PBH dark matter has a mass dispersity of at most 250001

- Hypothesis: #77 All dark matter is asteroid-mass black holes ([file](../../hypotheses/077-all-dark-matter-is-asteroid-mass-black-holes.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [077-asteroid-mass-pbh-dark-matter-has-a-mass-dispersity-of-at-mo-try3.lean](077-asteroid-mass-pbh-dark-matter-has-a-mass-dispersity-of-at-mo-try3.lean)

## Result
Let ρ(M) be the mass-density spectrum of primordial black holes (PBHs). Write I = ∫ M dρ(M) for its mass moment and n = ∫ dρ(M)/M for the PBH number density. Then in every world where the hypothesis holds:

  I · n ≤ 250001 · ρ_DM².

The hypothesis makes the total PBH density equal ρ_DM. So I/ρ_DM is the mass-weighted mean hole mass M_w, and ρ_DM/n is the mean mass per hole M_n. The statement is therefore a dispersity bound, M_w / M_n ≤ 250001. This ratio is the same polydispersity index used for polymer mass distributions. However the spectrum is shaped inside the window, the average mass per unit of dark matter can be at most about 2.5e5 times the average mass per hole. A few heavy holes cannot carry most of the mass while a much larger number of light holes sets the hole count.

## How it follows from the hypothesis
1. **No PBH mass outside the window** (`compl_null`). The hypothesis puts density ρ_DM in [a, b] = [1e17, 1e23] g. `pbh_le_DM` caps the total at ρ_DM. So the complement of [a, b] has measure 0, which means ρ-almost every hole mass lies in [a, b].
2. **Pointwise inequality** (`kant_pointwise`). For a ≤ M ≤ b we have (M − a)(b − M) ≥ 0, which is the same as M + ab/M ≤ a + b.
3. **Integrate it** (`integrated`). Integrating step 2 against ρ, which is supported on [a, b] by step 1, gives I + ab·n ≤ (a + b)·ρ(ℝ) ≤ (a + b)·ρ_DM. This forces I and n to be finite, so they can be treated as reals.
4. **AM-GM** (`real_bound`). 4ab·I·n ≤ (I + ab·n)² ≤ (a + b)²·ρ_DM².
5. **Numbers.** (a + b)²/(4ab) = (1e17 + 1e23)²/(4e40) ≈ 250000.5, which is at most 250001. Dividing by 4ab > 0 gives the result.

## Why the hypothesis is needed
The bound depends on both edges of the mass window together with all of ρ_DM sitting inside it. Take a world (`twoWorld`) with ρ_DM = 2 and the PBHs as the whole dark matter: one unit of density at 1e20 g and one at 1e40 g. Both populations outlive the universe (`lifetime_40` uses the monotonicity of the lifetime), so this is a valid World. Here I ≥ 1e40 and n ≥ 1e-20, so I·n ≥ 1e20, which is far above 250001·4. So the result fails once the black holes are allowed outside the asteroid-mass window.

```lean
open MeasureTheory

/-- Mass-weighted first moment of the PBH mass function, ∫ M dρ(M), in g^2 cm^-3. -/
def massMoment (w : World) : ENNReal := ∫⁻ M, ENNReal.ofReal M ∂w.pbh

/-- Number density of PBHs, ∫ dρ(M) / M, in cm^-3. -/
def numberDensity (w : World) : ENNReal := ∫⁻ M, ENNReal.ofReal (1 / M) ∂w.pbh

/-- Dispersity bound: (∫ M dρ) * (∫ dρ / M) ≤ 250001 * ρDM^2, i.e. the
mass-weighted mean hole mass is at most 250001 times the mean mass per hole. -/
def Result (w : World) : Prop :=
  massMoment w * numberDensity w ≤ ENNReal.ofReal (250001 * w.ρDM ^ 2)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: Not worth keeping. The result is the textbook Kantorovich inequality with a = 1e17 and b = 1e23 substituted in.

- **Match:** The English matches Result. The Hypothesis makes the total PBH density equal ρ_DM, so I·n ≤ 250001·ρ_DM² is the same as M_w/M_n ≤ 250001. The prose about `twoWorld` and `lifetime_40` comments on why the hypothesis is needed. It adds nothing to the claim itself.
- **From the wild part:**
  - **What the proof uses:** only the abstract fact that a positive measure with total mass ρ_DM sits entirely on [a, b], which it gets from the Hypothesis together with `pbh_le_DM`.
  - **What the proof ignores:** the physics. Hawking evaporation (`pbh_survive`, `lifetime`), the Schwarzschild radius, black holes and dark matter all play no part.
  - **Same result anywhere:** any finite measure on [a, b] satisfies (∫x dμ)(∫x⁻¹ dμ) ≤ (a+b)²/(4ab)·μ(ℝ)². That includes polymer molar masses, eigenvalues and asteroid sizes.
  - **Conclusion:** the hypothesis only supplies the endpoints of the interval. That is an instantiated, decorative use. The derivation steps (the pointwise (M−a)(b−M) ≥ 0, integrate, then AM-GM) are the standard proof of the Kantorovich inequality.
  - **No physics content:** 250001 is just (a+b)²/(4ab) for the stated window. It says nothing about lensing, survival or the abundance of the dark matter.
- **Novelty:** The Kantorovich inequality dates from 1948. The scalar weighted form (Σqᵢxᵢ)(Σqᵢ/xᵢ) ≤ (A+B)²/(4AB) for xᵢ in [A, B] is standard. So is the fact that equal weights at a and b attain it. Applying it to polydispersity (Đ = Mw/Mn) is an immediate corollary. I found no source that applies it to PBH mass functions, but that is because the application is trivial, not because it is new.
- **Search:** one search for "Kantorovich inequality bounded support polydispersity index bound (a+b)^2/(4ab)" returned the sources below.

Sources:
- [Kantorovich inequality – Wikipedia](https://www.Wikipedia.org/wiki/Kantorovich_inequality)
- [MathWorld: Kantorovich Inequality](https://mathworld.wolfram.com/KantorovichInequality.html)
- [Bounds on Ratios of Means](https://typeset.io/pdf/bounds-on-ratios-of-means-afcninof9s.pdf)
- [John D. Cook blog](https://www.johndcook.com/blog/?p=62204)
- [Kantorovich-type inequalities (LSE)](https://researchonline.lse.ac.uk/id/eprint/55891)
- [revistas.unal.edu.co](https://revistas.unal.edu.co/index.php/recolma/article/download/33021/33047/122385)
- [arXiv 1512.02591](https://arxiv.org/pdf/1512.02591)
- [arXiv 1708.04547](https://arxiv.org/abs/1708.04547)
- [Kyoto RIMS Kokyuroku 975](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/0975-11.pdf)
- [cavac.at mirror](https://cavac.at/cavacopedia/Kantorovich%20inequality)
