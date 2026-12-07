# All-of-dark-matter kiloparsec waves put over 10^88 quanta in each de Broglie cube near the Sun

- Hypothesis: #76 Dark matter is a galaxy-sized quantum wave ([file](../../hypotheses/076-dark-matter-is-a-galaxy-sized-quantum-wave.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [076-all-of-dark-matter-kiloparsec-waves-put-over-10-88-quanta-in-try2.lean](076-all-of-dark-matter-kiloparsec-waves-put-over-10-88-quanta-in-try2.lean)

## Result

Take the standard local dark-matter density near the Sun, 0.3 GeV/cm³ (3×10¹⁴ eV/m³). Count the particles of the species that sit in one cube whose side is the halo de Broglie wavelength. If the hypothesis holds, that count is at least 10⁸⁸.

The count is N = f·ρ_local/(m c²)·λ³. It measures the mean occupation per wave cell. When N is this large, the dark matter acts as a classical field rather than as particles. Such huge occupation is allowed only for bosons: under Pauli exclusion, a fermion species can hold at most a few quanta per cell. This Pauli remark is the physical reading only. The Lean statement proves the size bound, not the Pauli argument.

For contrast, a 100 GeV WIMP has about 3×10³ particles per m³ near the Sun. With a halo de Broglie wavelength of millimetres or less, that gives far below one particle per cell.

## How it follows from the hypothesis

1. Because the species is all of the dark matter (`fraction = 1`), its number density is the full local density divided by the particle mass. In Lean this is `rw [hf, one_mul]`.
2. The mass is at most 1e-20 eV, so the number density is at least 3×10¹⁴ / 10⁻²⁰ = 3×10³⁴ per m³ (lemma `hn`, via `le_div_iff₀` and `linarith`).
3. The wavelength is at least kpc/10, and kpc/10 ≥ 3×10¹⁸ m (`hk`, `hL`).
4. Cubing gives a volume of at least (3×10¹⁸)³ ≥ 2.7×10⁵⁵ m³ (`hL3`, via `pow_le_pow_left₀`).
5. Multiplying the two lower bounds of nonnegative quantities gives N ≥ 3×10³⁴ × 2.7×10⁵⁵ ≈ 8×10⁸⁹ ≥ 10⁸⁸ (`mul_le_mul`).

## Why the hypothesis is needed

The bound needs all three parts of the claim together:
- the species is all of the dark matter, not a trace component;
- it is ultralight, not a WIMP-like mass;
- its wavelength is galactic in size.

Drop any one and the count collapses. For example, in a world where the species makes up none of the dark matter (`fraction = 0`), the count is 0 (`needs`). A heavy particle or a short wavelength likewise gives a count below one.

```lean
/-- Local dark-matter energy density near the Sun, 0.3 GeV/cm³, in eV per m³. -/
def rhoLocal : ℝ := 3e14

/-- Mean number of quanta of the species inside one cube whose side is the
    halo de Broglie wavelength, at the local dark-matter density
    (number density = fraction · ρ / (m c²), both in eV units). -/
def occ (w : World) : ℝ :=
  w.fraction * rhoLocal / w.massEV * deBroglie w ^ 3

/-- More than 10^88 dark-matter quanta share each de Broglie volume near the Sun. -/
def Result (w : World) : Prop :=
  (1e88 : ℝ) ≤ occ w
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The headline claim and the Result statement match: if the hypothesis holds, at least 10^88 quanta sit in each de Broglie cube near the Sun. The English does say "over" where Lean has ≥, but that is harmless. The Pauli reading is clearly labelled as interpretation, and the Lean does not claim it. One weak spot: the "Why the hypothesis is needed" section says a heavy particle or a short wavelength gives fewer than one particle per cell. Lean does not prove that. Only the `fraction = 0` counterexample is proved. Since this sits in a side section, I still count the main claim as a match.
- **FROM_WILD.** The Result is arithmetic on the hypothesis's own numbers, not a consequence of its physics. `occ` is defined as f·ρ/m·λ³. The proof takes the bounds `fraction = 1`, `massEV ≤ 1e-20` and `deBroglie ≥ kpc/10` from the hypothesis and multiplies them: 3e34 × 2.7e55 ≥ 1e88. Several things make this hollow:
  - The wild physical content is that halos behave as quantum waves, with soliton cores and no small halos. None of that is used.
  - The boson condition (`Even twiceSpin`) is never used, so the Pauli/boson link the English stresses has no part in the proof.
  - `vHalo` has no physical constraint, so the wavelength range is simply assumed rather than derived from galaxy dynamics.
  - The Result is a numerical restatement of "kpc-scale wavelength plus ultralight mass plus all of dark matter". In effect it instantiates the hypothesis's parameters into a formula.
- **NOVELTY.** A huge occupation number per de Broglie volume is the standard reason fuzzy dark matter is treated as a classical field obeying Schrödinger–Poisson. Hui et al. 2017 and later reviews state it explicitly, with a scaling of roughly 10^9x × (m/1e-22 eV)^-4. My search confirmed the classical-field and occupation-number argument in the literature, though not the exact 10^94 prefactor. Sources:
  - [A Quantum Description of Wave Dark Matter (arXiv 2408.04696)](https://arxiv.org/html/2408.04696v2): defines n = ρ/m and V_dB ≃ (mv)^-3.
  - [Probing ultralight dark fields (arXiv 2401.00043)](https://arxiv.org/pdf/2401.00043): bosons below about 30 eV behave classically in a Milky Way halo.
  - [Nube / fuzzy DM (arXiv 2404.05375)](https://arxiv.org/pdf/2404.05375): occupation per de Broglie volume is high enough for a classical field description.
  - [Dark Matter Constraints from Small-Scale Structure (arXiv 2607.28564)](https://arxiv.org/pdf/2607.28564)
- **Verdict.** Not worth keeping. The result is a back-of-envelope consequence that is decades old, and it is derived from the hypothesis's numeric bounds rather than from its physics.
