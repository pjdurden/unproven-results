# Swirling wave dark matter has a minimum circulation and a minimum loop size

- Hypothesis: #76 Dark matter is a galaxy-sized quantum wave ([file](../../hypotheses/076-dark-matter-is-a-galaxy-sized-quantum-wave.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-15
- Status: REJECTED
- Lean: [076-swirling-wave-dark-matter-has-a-minimum-circulation-and-a-mi-try1.lean](076-swirling-wave-dark-matter-has-a-minimum-circulation-and-a-mi-try1.lean)

## Result
Take any smooth closed loop in a halo on which the dark matter wave does not vanish, and measure the net circulation of the dark matter flow around it (the line integral of the mean velocity). If the circulation is not exactly zero, then:

1. **Minimum strength.** Its size is at least 1.2 kpc km/s. On a circle of radius 1 kpc, the mean flow speed around the circle is therefore either exactly zero or at least about 0.19 km/s. Arbitrarily slow net rotation is forbidden.
2. **Minimum size.** If the flow along the loop is nowhere faster than the typical halo speed, the loop is at least 0.1 kpc (about 326 light years) long. Around any shorter loop of this kind, the dark matter has exactly zero net swirl.

The wave is an arbitrary once continuously differentiable complex field at one instant. No equation of motion, symmetry, or halo profile is assumed. The flow is the mass-weighted mean of the wave's velocity, (ħ/m) Im(∇ψ/ψ), and an arbitrary velocity field for any other dark matter. The share of each component is taken to be uniform in space.

## How it follows from the hypothesis
1. **Phase winding** (`winding`). Let g be the wave along the loop and q = g'/g. The product g(s) exp(-∫₀ˢ q) has zero derivative, so it is constant. The loop closes, so exp(∫₀¹ q) = 1, and the integral of Im q is 2π times an integer.
2. **Quantized circulation** (`wave_circ`). The chain rule along the loop turns this into: wave circulation = n h/m, with n an integer.
3. **All dark matter is the wave** (`dark_eq`). Since the fraction is 1, the other component drops out, and the total dark matter circulation is n h/m.
4. **The quantum is galactic** (`quantum_ge`). Since m ≤ 1e-20 eV, h/m is at least 1.2 kpc km/s. A nonzero n then gives the minimum strength.
5. **Minimum size** (`main`). If the flow speed is at most v, the circulation is at most v times the loop length. Nonzero circulation is at least h/m = λv, so the length is at least λ. The hypothesis gives λ ≥ 0.1 kpc.

The integer spin clause is not used in the proof. It is the physical reason a single classical wave can describe the dark matter.

## Why the hypothesis is needed
An explicit vortex, ψ = x + iy on the unit circle, has circulation equal to (fraction) × h/m when any other dark matter is at rest. This gives three facts:

- `needs`: a 1 eV boson making up all of dark matter violates the Result, because its circulation quantum is far too small.
- `needs_fraction`: a 1e-20 eV boson making up only half of dark matter also violates it.
- `mass_bound`: if the Result holds and the species has a nonzero share f of dark matter, then its mass is at most 1.01e-20 × f eV. The Result therefore recovers the upper end of the ultralight mass window to within one percent. It does not recover the whole hypothesis: it says nothing about spin, for example.

```lean
/-- Physical space, coordinates in metres. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- Component along `e` of the velocity field of the matter wave `ψ` at `x`:
    (hbar / m) * Im (dψ(e) / ψ), with m = massEV * eV / c^2. -/
def waveFlow (w : World) (ψ : Space → ℂ) (x e : Space) : ℝ :=
  hbar / (w.massEV * eV / cLight ^ 2) * (fderiv ℝ ψ x e / ψ x).im

/-- Component along `e` of the mass-weighted mean velocity of all dark matter:
    a share `fraction` moves with the wave, and the rest has an arbitrary
    velocity field `u`. -/
def darkFlow (w : World) (ψ : Space → ℂ) (u : Space → Space) (x e : Space) : ℝ :=
  w.fraction * waveFlow w ψ x e + (1 - w.fraction) * ∑ i : Fin 3, u x i * e i

/-- Circulation of the dark matter flow around the loop `γ`, in m^2 / s. -/
def circulation (w : World) (ψ : Space → ℂ) (u : Space → Space) (γ : ℝ → Space) : ℝ :=
  ∫ t in (0:ℝ)..1, darkFlow w ψ u (γ t) (deriv γ t)

/-- Length of the loop `γ`, in metres. -/
def loopLength (γ : ℝ → Space) : ℝ :=
  ∫ t in (0:ℝ)..1, ‖deriv γ t‖

/-- Nonzero circulation of dark matter around a closed loop is at least
    1.2 kpc km/s, and if the flow on the loop is nowhere faster than the
    typical halo speed, then the loop is at least 0.1 kpc long. -/
def Result (w : World) : Prop :=
  ∀ (ψ : Space → ℂ) (u : Space → Space) (γ : ℝ → Space),
    ContDiff ℝ 1 ψ → ContDiff ℝ 1 γ → Function.Periodic γ 1 →
    (∀ t, ψ (γ t) ≠ 0) →
    circulation w ψ u γ ≠ 0 →
    1.2 * kpc * 1000 ≤ |circulation w ψ u γ| ∧
    ((∀ t, |darkFlow w ψ u (γ t) (deriv γ t)| ≤ w.vHalo * ‖deriv γ t‖) →
      kpc / 10 ≤ loopLength γ)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**Match**
- The Lean gives |circulation| ≥ 1.2 kpc km/s when the circulation is nonzero. It also gives loop length ≥ 0.1 kpc when the tangential flow is at most vHalo. The English says the same.
- My arithmetic check gives h/m ≈ 3.72e22 m²/s ≈ 1.205 kpc km/s at 1e-20 eV. Dividing 1.2 by 2π gives about 0.19 km/s on a 1 kpc circle, as stated.
- The English states its main caveats: the wave must not vanish on the loop, the fractions are uniform in space, and only flow along the loop is bounded.
- "Arbitrarily slow net rotation is forbidden" must be read as applying only to such loops, at one instant.
- `needs`, `needs_fraction` and `mass_bound` are side theorems, not part of Result. Their Lean was not shown, so I did not assess them.

**From the wild part**
- The hypothesis is not logically idle. The mass ceiling and fraction = 1 are used, and the described counterexamples at 1 eV and at half fraction show that Result can fail without them. I still answer NO, for these reasons:
  1. **The main content is standard mathematics.** Circulation = n h/m is the Onsager–Feynman winding-number argument. It holds for any single-valued, nonvanishing complex field and any mass.
  2. **The key physics is in the definitions.** `waveFlow` assumes that one classical complex wave describes the dark matter, with velocity (ħ/m) Im(∇ψ/ψ). Hypothesis does not supply this. The integer-spin clause, offered as its physical justification, is never used.
  3. **Part 1 is an instantiation.** It puts m ≤ 1e-20 eV into h/m. The 1.2 kpc km/s figure is the assumed mass ceiling in other units, and `mass_bound` recovering that ceiling to within 1% points the same way.
  4. **Part 2 is close to a restatement.** The speed cap gives length ≥ h/(m v) = λ. The bound λ ≥ 0.1 kpc is then a clause of Hypothesis, copied into the conclusion.

**Novelty**
- I searched for quantized circulation in fuzzy dark matter, for vortex ring size against de Broglie wavelength, and for the circulation quantum and minimum angular momentum in ultralight boson halos.
- **Hui, Joyce, Landry, Li, "Vortices and waves in light dark matter"** (https://arxiv.org/abs/2004.01188, full text https://ar5iv.labs.arxiv.org/html/2004.01188):
  - Eqs. 2.3–2.4 give C = ∮v·dl = 2πn/m with n an integer (ħ = 1), for this same dark matter model. They say the vorticity "must be quantized, as in a superfluid".
  - It gives the circulation velocity as about 1/(m r⊥) and treats λ_dB = 2π/(mv) as the natural vortex scale. Part 2 follows at once by capping the speed at v.
- **"Angular momentum and the absence of vortices in the cores of fuzzy dark matter haloes"** (https://arxiv.org/abs/2101.04958):
  - It states that circulation is an integer multiple of κ = h/m.
  - It uses ħ per particle as the minimum angular momentum for one central vortex, which is a closely related threshold.
- **Related work on vortices in ultralight dark matter:** https://arxiv.org/abs/2501.02297 and https://arxiv.org/abs/1108.4290. I saw these only as search results. The PDF of the second could not be read, so I do not rely on either.
- I did not find the exact figure "1.2 kpc km/s", or the 0.1 kpc loop-length bound stated as a theorem. Both are one-line substitutions into the published formula, so I count the result as KNOWN.

**Verdict:** not worth keeping as a discovery. It is a correct formalization of textbook circulation quantization, evaluated at the assumed mass limit.
