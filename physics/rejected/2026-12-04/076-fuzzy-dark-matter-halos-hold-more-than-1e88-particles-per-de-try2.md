# Fuzzy dark matter halos hold more than 1e88 particles per de Broglie volume

- Hypothesis: #76 Dark matter is a galaxy-sized quantum wave ([file](../../hypotheses/076-dark-matter-is-a-galaxy-sized-quantum-wave.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [076-fuzzy-dark-matter-halos-hold-more-than-1e88-particles-per-de-try2.lean](076-fuzzy-dark-matter-halos-hold-more-than-1e88-particles-per-de-try2.lean)

## Result

Take any galactic region where the total dark-matter mass density is at least ρ = 1e-23 kg/m³. That is about 0.0056 GeV/cm³, roughly 70 times below the dark-matter density near the Sun. In such a region, the number of particles of the species that fall inside one cube whose side is their de Broglie wavelength is at least 1e88:

N = fraction · ρ · λ³ / m ≥ 1e88, with m = massEV · eV / c² in kg.

N is the mean occupation of a single de Broglie cell. A value this large means the dark matter acts as a classical field. It does not act as a gas of separate particles.

## How it follows from the hypothesis

1. The hypothesis sets `fraction = 1`, so the species carries the whole density ρ. This gives N = ρ λ³ / m.
2. The hypothesis gives a wavelength of at least kpc/10 ≈ 3.086e18 m, which is a macroscopic length. Since cubing preserves order for nonnegative numbers, λ³ ≥ (kpc/10)³ ≈ 2.94e55 m³.
3. The hypothesis caps the mass at 1e-20 eV. Writing m = massEV · (eV/c²), this means m ≤ 1e-20 · eV/c² ≈ 1.78e-56 kg, so 1e88 · m ≤ 1.8e32.
4. With ρ ≥ 1e-23 kg/m³ and step 2, ρ λ³ ≥ 1e-23 · (kpc/10)³ ≈ 2.94e32 ≥ 1.8e32.
5. Clearing the positive denominator m and combining steps 3 and 4 gives 1e88 · m ≤ ρ λ³, which is N ≥ 1e88.

## Why the hypothesis is needed

The bound uses three parts of the claim together:
- all the dark matter is this one species,
- the particle is extremely light,
- the wavelength is galactic in size.

If a species makes up none of the dark matter (`fraction = 0`), its occupation is 0 at every density, and the Result fails. The theorem `needs` proves this. An ordinary heavy candidate also breaks the bound by a huge margin. For example, a 100 GeV particle at 2e5 m/s has a wavelength of about 1e-11 m. Its occupation at these densities is around 1e-46, so it is far from the field regime.

```lean
/-- Rest mass of the particle in kilograms. -/
def particleMassKg (w : World) : ℝ :=
  w.massEV * eV / cLight ^ 2

/-- Mean number of particles of this species in a cube whose side is
    their de Broglie wavelength, when the total dark-matter mass density
    is `ρ` (kg / m³). -/
def occupation (w : World) (ρ : ℝ) : ℝ :=
  w.fraction * ρ * deBroglie w ^ 3 / particleMassKg w

/-- Wherever the dark-matter density is at least 1e-23 kg/m³, more than
    1e88 particles share each de Broglie volume. -/
def Result (w : World) : Prop :=
  ∀ ρ : ℝ, 1e-23 ≤ ρ → 1e88 ≤ occupation w ρ
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English overstates the Result in three ways.
  - The title says "more than 1e88", but `Result` only proves `1e88 ≤ occupation`. That is "at least", not "more than".
  - The sentence "the dark matter acts as a classical field. It does not act as a gas of separate particles" is a physical interpretation. Nothing in `Result` formalises it.
  - The text cites a theorem `needs` that does not appear in the Lean shown.

  The core inequality does match. The "about 70× below local density" comment is fine (local density is about 0.3–0.4 GeV/cm³, giving roughly 55–70×). The extra claims are still enough to answer NO.
- **From the wild part.** The proof is plain arithmetic on the hypothesis's own parameter bounds: `fraction = 1`, `massEV ≤ 1e-20`, and `λ ≥ kpc/10`. You plug them into N = ρλ³/m, and 1e-23·(3.086e18)³ / 1.78e-56 ≈ 1.6e88. The physical idea, quantum mechanics at galactic scale, is never used. Only the numerical ranges that define it are.

  Most of the work is done by the clause "wavelength of at least 0.1 kpc". At m = 1e-20 eV that clause quietly forces v ≲ 1 km/s, which is unrealistically slow for halo particles. So the bound is mostly an artefact of how the ranges were encoded, not a consequence of fuzzy dark matter physics. This is a restatement: the halo occupation number is huge because λ is huge and m is tiny.

  The counterexamples are also trivial. `fraction = 0` makes N zero, and a 100 GeV WIMP simply sits outside the hypothesis's mass range, so it shows nothing about the claim.
- **Novelty.** It's already known that fuzzy dark matter halos have enormous occupation per de Broglie volume, and that this justifies treating them as a classical field. It is the standard justification for the classical-field (Schrödinger–Poisson) description. Hui's 2021 review gives N_dB ~ (34 eV/m)⁴ (250 km/s / v)³, which is about 1e86 for m = 1e-20 eV at Milky Way speeds and much larger at 1e-22 eV. The difference from 1e88 comes only from the low velocity forced by the wavelength clause. Hui, Ostriker, Tremaine and Witten (2016) frame fuzzy dark matter the same way, as a classical wave with kpc-scale wavelength.
- **Searches.** One web search: "fuzzy dark matter occupation number de Broglie volume classical field Hui Ostriker Tremaine Witten".
- **Verdict.** Not worth keeping. It is arithmetic on parameter ranges that reproduces a textbook estimate, with an English gloss that goes beyond the formal statement.

Sources:
- [Hui, Ostriker, Tremaine, Witten 2016 ,  arXiv:1610.08297](https://arxiv.org/abs/1610.08297v2)
- [ar5iv version of 1610.08297](https://ar5iv.arxiv.org/html/1610.08297)
- [Hui 2021 review, Wave Dark Matter ,  arXiv:2101.11735](https://arxiv.org/pdf/2101.11735.pdf)
- [Vortices and waves in light dark matter ,  arXiv:2004.01188](https://arxiv.org/pdf/2004.01188)
- [arXiv:2408.04696 (de Broglie volume definition)](https://export.arxiv.org/pdf/2408.04696)
