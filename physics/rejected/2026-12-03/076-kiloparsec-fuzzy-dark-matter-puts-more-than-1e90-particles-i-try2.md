# Kiloparsec fuzzy dark matter puts more than 1e90 particles in each de Broglie volume

- Hypothesis: #76 Dark matter is a galaxy-sized quantum wave ([file](../../hypotheses/076-dark-matter-is-a-galaxy-sized-quantum-wave.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [076-kiloparsec-fuzzy-dark-matter-puts-more-than-1e90-particles-i-try2.lean](076-kiloparsec-fuzzy-dark-matter-puts-more-than-1e90-particles-i-try2.lean)

## Result
Take the reference halo density ρ = 0.4 GeV/cm³, which is 4e14 eV per m³. Let the species make up a share `fraction` of it. Its number density is then fraction · ρ / (m c²). The occupation number is this number density times λ³, where λ is the de Broglie wavelength. If the hypothesis holds, two things follow:

1. The occupation number is at least 1e90, so each de Broglie volume holds an enormous number of particles.
2. This occupation is allowed by quantum statistics. Either the species is a boson, or its occupation per cell is at most 2s+1, the Pauli limit for a fermion of spin s.

The mass window and the kiloparsec wavelength alone do not give this. A species that makes up none of the dark matter fails part 1. A spin-1/2 fermion with the same mass, a kiloparsec wavelength and the full abundance breaks the Pauli limit, so it fails part 2.

## How it follows from the hypothesis
1. Split the hypothesis into four parts: an even `twiceSpin` (a boson), `fraction = 1`, a mass between 1e-22 and 1e-20 eV, and a wavelength between kpc/10 and 10 kpc.
2. The species is all of the dark matter, so its number density is ρ/m. Since m ≤ 1e-20 eV, this is at least 4e14 / 1e-20 = 4e34 per m³.
3. The wavelength is at least kpc/10, which is at least 3e18 m. Cubing preserves the order, so λ³ ≥ 2.7e55 m³ (by `gcongr`).
4. Multiplying the two bounds gives an occupation of at least 4e34 · 2.7e55 = 1.08e90, which is at least 1e90 (lemma `occ_big`).
5. Because twiceSpin is even, the quantum-statistics condition holds through its boson branch.

## Why the hypothesis is needed
- `needs`: if the species makes up none of the dark matter (fraction 0), its occupation is 0 and the Result fails. This uses the "all of dark matter" part of the hypothesis.
- `fermion_fails`: take a spin-1/2 particle of mass 1e-22 eV moving at 1e5 m/s, with fraction 1. Its wavelength is at least kpc/10 and its occupation is at least 1e90. That is far above the Pauli limit of 2, so the Result fails. The boson part of the hypothesis is what makes the predicted occupation physically possible. This is a Pauli-blocking argument of the Tremaine-Gunn type, applied to the hypothesis's own numbers.

```lean
/-- Reference halo dark-matter density, 0.4 GeV/cm³, in eV per m³. -/
def rhoRef : ℝ := 4e14

/-- Mean number of particles of this species in one de Broglie volume λ³
    at the reference halo density. -/
def occupation (w : World) : ℝ :=
  w.fraction * rhoRef / w.massEV * (deBroglie w) ^ 3

/-- Consistency with quantum statistics: either bosons, or at most
    2s+1 particles per de Broglie cell (Pauli exclusion for spin s). -/
def PauliAllowed (w : World) : Prop :=
  Even w.twiceSpin ∨ occupation w ≤ (w.twiceSpin : ℝ) + 1

def Result (w : World) : Prop :=
  1e90 ≤ occupation w ∧ PauliAllowed w
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The body of the English text follows `Result` closely. But the title says "more than 1e90" and the Lean only proves `1e90 ≤ occupation`. That is a small overstatement. The rule is to answer NO when unsure, and the claim is not exact, so MATCH is NO. Two more points: the result holds only at one fixed reference density, rhoRef = 4e14 eV/m³, not in real halos. And the occupation uses the full λ³ with no 2π or other order-one factors, which is a convention choice.
- **FROM_WILD.** The conclusion only multiplies numbers that the hypothesis already gives as bounds: number density ρ/m with m ≤ 1e-20 eV and fraction = 1, times λ³ with λ ≥ kpc/10. So 4e34 · 2.7e55 ≥ 1e90 is just arithmetic on inputs the hypothesis states directly. Nothing about quantum behaviour at galactic scales is used. The `PauliAllowed` part follows at once from the `Even twiceSpin` conjunct through the left side of the "or", so it is decorative. The `needs` and `fermion_fails` checks only show that the hypothesis's own conjuncts are used once each. They don't show that any physics content is involved. In short, the result is the hypothesis's numbers fed through a definition.
- **NOVELTY.** Huge occupation numbers for ultralight bosons are a standard point in the literature. They are the usual reason for treating fuzzy dark matter as a classical wave field. Lam Hui's 2021 review (arXiv:2101.11735) gives N_dB ~ (34 eV/m)^4 (250 km/s / v)^3, which is about 1e94 at m = 1e-22 eV. That is consistent with the ≥1e90 bound proved here. The idea that a fermion with a kiloparsec wavelength would break the Pauli limit is the classic Tremaine–Gunn argument, which sets a lower bound of roughly tens of eV on fermion dark-matter mass. That is also well known.
- **Verdict.** Not worth keeping. It is a known back-of-envelope calculation, the title overstates the claim slightly, and the hypothesis's wild part is not doing any work.

Sources:
- [Hui, Ostriker, Tremaine, Witten, arXiv:1610.08297](https://arxiv.org/abs/1610.08297)
- [Hui, "Wave Dark Matter" review, arXiv:2101.11735](https://arxiv.org/pdf/2101.11735.pdf)
- [ar5iv of 1610.08297](https://ar5iv.labs.arxiv.org/html/1610.08297)
