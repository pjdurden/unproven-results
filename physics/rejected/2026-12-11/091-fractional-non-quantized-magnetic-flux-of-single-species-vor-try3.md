# Fractional, non-quantized magnetic flux of single-species vortices in megabar liquid metallic hydrogen

- Hypothesis: #91 Metallic hydrogen is a superconducting superfluid ([file](../../hypotheses/091-metallic-hydrogen-is-a-superconducting-superfluid.md), [Lean](../../formal/H091.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [091-fractional-non-quantized-magnetic-flux-of-single-species-vor-try3.lean](091-fractional-non-quantized-magnetic-flux-of-single-species-vor-try3.lean)

## Result
Suppose a megabar metallic liquid holds an electron condensate and a proton condensate at the same time. Consider a vortex that winds the phase of one species only. Its far-field London energy has a unique minimum at a definite enclosed magnetic flux, measured in units of the flux quantum h/e of a single carrier charge.
- A vortex in the proton phase alone holds a flux fp with 0 < fp < 1.
- A vortex in the electron phase alone holds a flux −fe with 0 < fe < 1.
- The two fluxes add up to exactly one quantum: fp + fe = 1.

So the magnetic flux of these vortices is not quantized. One whole flux quantum only appears when an electron vortex and a proton vortex are bound together.

`Result` does not state the values fp = Kp/(Ke+Kp) and fe = Ke/(Ke+Kp). They are only the witnesses used in the proof. Here Ke = ρe/me and Kp = ρp/mp are the London stiffnesses. The masses and the condition me < mp are never used.

## How it follows from the hypothesis
1. (`alpha_neg`) In this GL model a species is condensed only if α < 0. If α ≥ 0, then ρ = 0 minimises αρ + (β/2)ρ² on ρ ≥ 0, which contradicts `GLCondensed`.
2. (`eqDensity_pos`, then `main`) When α < 0 and β > 0, the equilibrium density max(0, −α/β) is strictly positive. Dividing by a positive mass makes both stiffnesses strictly positive: Ke > 0 and Kp > 0. For the proton mass, mp > me > 0.
3. A vortex has electron winding ne, proton winding np and enclosed flux a. The gauge-invariant gradients scale as (ne + a)/r for charge −e and (np − a)/r for charge +e. The far-field energy per logarithmic radius is therefore E(a) = Ke/2 (ne+a)² + Kp/2 (np−a)².
4. (`proton_vortex`) For the proton vortex (ne, np) = (0, 1), set f = Kp/(Ke+Kp). Completing the square gives E(a) = E(f) + (Ke+Kp)/2 (a−f)². This is a polynomial identity that only uses f(Ke+Kp) = Kp.
5. (`electron_vortex`) For the electron vortex (1, 0), set g = Ke/(Ke+Kp). The same step gives E(a) = E(−g) + (Ke+Kp)/2 (a+g)².
6. (`core`) Since Ke + Kp > 0, the square term is strictly positive whenever a is not the minimiser, so each minimiser is strict and unique. Also f, g > 0 and (f+g)(Ke+Kp) = Ke+Kp, so f + g = 1. Together these give 0 < f < 1 and 0 < g < 1.
7. The pressure, temperature, liquid and metal conditions are the ones supplied by the hypothesis.

## Why the hypothesis is needed
Take a world with αe = αp = +1 at every pressure and temperature, so neither species condenses, and let it be liquid and metallic everywhere. Then both stiffnesses are zero and E(a) is the same for every a. No flux value is a strict unique minimiser, so `Result` fails (`needs`). The fractional value really needs both condensates together:
- with only electrons condensed, the proton-vortex minimiser is a = 0;
- with only protons condensed, it is a = 1.

In both of those cases the flux comes out as a whole number. A value strictly between 0 and 1 appears only when two oppositely charged condensates share the same gauge field, and that coexistence is exactly the wild part of the hypothesis.

```lean
/-- Homogeneous GL equilibrium density: the minimiser of `glFree α β` on `ρ ≥ 0`. -/
def eqDensity (α β : ℝ) : ℝ := max 0 (-α / β)

/-- London phase stiffness of the electron condensate, `ρe / me`. -/
def stiffE (w : World) (P T : ℝ) : ℝ := eqDensity (w.αe P T) (w.βe P T) / w.me

/-- London phase stiffness of the proton condensate, `ρp / mp`. -/
def stiffP (w : World) (P T : ℝ) : ℝ := eqDensity (w.αp P T) (w.βp P T) / w.mp

/-- Far-field London energy (per unit of `2π ln R`) of a vortex with electron phase
    winding `ne`, proton phase winding `np`, enclosing magnetic flux `a` in units of
    the flux quantum `h/e`. Electrons carry charge `-e`, protons `+e`. -/
def vortexE (w : World) (P T ne np a : ℝ) : ℝ :=
  stiffE w P T / 2 * (ne + a) ^ 2 + stiffP w P T / 2 * (np - a) ^ 2

/-- In megabar metallic liquid hydrogen, a pure proton vortex has a unique equilibrium
    flux `fp` and a pure electron vortex a unique equilibrium flux `-fe`, with both
    strictly between zero and one flux quantum and `fp + fe = 1`. -/
def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    ∃ fp fe : ℝ, 0 < fp ∧ fp < 1 ∧ 0 < fe ∧ fe < 1 ∧ fp + fe = 1 ∧
      (∀ a : ℝ, a ≠ fp → vortexE w P T 0 1 fp < vortexE w P T 0 1 a) ∧
      (∀ a : ℝ, a ≠ -fe → vortexE w P T 1 0 (-fe) < vortexE w P T 1 0 a)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The three bullet points and the uniqueness claim agree with `Result`. The English goes further in two places. First, it says "One whole flux quantum only appears when an electron vortex and a proton vortex are bound together." `Result` says nothing about composite (1,1) vortices, or about whole quanta appearing only in that case. Second, it says these vortices are "not quantized" in general. `Result` only covers the two single-species windings (0,1) and (1,0) at one chosen (P,T). There is also a unit problem. The hypothesis talks about Cooper-pair condensates, which carry charge 2e, so the natural flux quantum is h/2e. The model instead gives each condensate charge ±e and uses h/e. The convention holds together internally, but "the flux quantum h/e of a single carrier charge" mislabels the physics. Since I'm unsure, I answer NO.
- **FROM_WILD.** The argument is standard two-component London theory: complete the square in E(a) = Ke/2 (ne+a)² + Kp/2 (np−a)² with Ke, Kp > 0. The hypothesis does only one thing here: it provides two positive stiffnesses at some (P,T), through "α<0 ⇒ ρ>0". The liquid, metal, pressure and temperature conditions are passed straight through. The masses and me < mp are never used, as the write-up itself admits. The result holds for any two condensates of opposite charge sharing one gauge field, so nothing about hydrogen is involved. The `needs` counterexample only shows that you need nonzero stiffnesses, which is trivial. Calling this "the wild part" is decoration. The result follows from the modelling assumptions plus known mathematics.
- **NOVELTY.** This is textbook Babaev. Fractional flux per single-component vortex, Φ = Φ0·Kp/(Ke+Kp), is the main result of Babaev 2002, and Babaev–Sudbø–Ashcroft discuss it explicitly for liquid metallic hydrogen with electron and proton condensates. Babaev–Jäykkä–Speight 2009 extend it further (delocalized flux, flux inversion), also for metallic hydrogen.
- **Searches:** "Babaev fractional flux vortices metallic hydrogen electron proton condensate".
- **Sources:**
  - [Babaev, Vortices with fractional flux in two-gap superconductors (cond-mat/0111192)](https://arxiv.org/pdf/cond-mat/0111192)
  - [Babaev–Sudbø–Ashcroft, superconductor-to-superfluid transition in liquid metallic hydrogen (cond-mat/0410408)](https://arxiv.org/pdf/cond-mat/0410408)
  - [Babaev–Jäykkä–Speight, Magnetic field delocalization and flux inversion in fractional vortices (0903.3339)](https://arxiv.org/pdf/0903.3339)
  - [Stable fractional flux vortices in two-component superconductors (1008.1194)](https://arxiv.org/pdf/1008.1194)
  - [Babaev, cond-mat/0201547](https://web3.arxiv.org/pdf/cond-mat/0201547)
- **Verdict:** not worth keeping.
