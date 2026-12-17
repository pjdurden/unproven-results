# A main-sequence-looking star with missing power, and a lower bound on its core black-hole mass from that missing power

- Hypothesis: #46 Some stars have black holes in their cores ([file](../../hypotheses/046-some-stars-have-black-holes-in-their-cores.md), [Lean](../../formal/H046.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [046-a-main-sequence-looking-star-with-missing-power-and-a-lower-try3.lean](046-a-main-sequence-looking-star-with-missing-power-and-a-lower-try3.lean)

## Result

In some World, at some time in the life of some star:

1. the star's radius and luminosity agree with the main-sequence relations for its mass, within the observational scatter;
2. its surface luminosity L is strictly larger than its nuclear power plus its thermal and gravitational power, so some power is unaccounted for;
3. that missing power gives a minimum total mass for the black holes in the star's core:

   κ (L − L_nuc − L_grav) ≤ 4πGc · (total mass of the holes in the core).

The left side depends only on the luminosity and the internal power budget. The right side is mass hidden inside a star that looks ordinary. The missing power therefore sets how much hidden black-hole mass the core must hold. This is not the Eddington limit for a single hole. It bounds the combined mass of all the holes in the core, using the luminosity the star actually emits.

## How it follows from the hypothesis

1. The hypothesis gives a star s, a hole b and a time t in the stellar phase. At t the star looks ordinary and 0 < L_acc(b, t).
2. Capture at birth gives a time t_c ≤ birth such that b is in the core for all of [t_c, stop]. Since t_c ≤ birth ≤ t ≤ stop, b is in the core at t. This step needs the capture: a hole accreting outside the core adds nothing to the energy-balance sum.
3. Energy balance at t rearranges to L − (L_nuc + L_grav) = Σ_b' 1[b' in core] · L_acc(b', t).
4. Each L_acc = eff · acc · c² is non-negative, so every term of the sum is non-negative. The sum is therefore at least its b term, which is L_acc(b, t) > 0. So the missing power is positive.
5. For each hole in the core, the Eddington condition L_acc ≤ 4πGc·m/κ with κ > 0 gives κ·L_acc ≤ 4πGc·m. Holes outside the core give 0 ≤ 0. Moving κ and 4πGc inside the sums and adding term by term gives: κ times the missing power ≤ 4πGc times the core hole mass.
6. The ordinary-looking condition carries over unchanged from the hypothesis.

## Why the hypothesis is needed

Take the toy world `demoW 0`. It satisfies every modelling assumption, but its accretion strength is zero. There L = 1, L_nuc = 1 and L_grav = 0, so no power is missing and the Result fails. This holds whatever the other parameters are.

The modelling assumptions alone never make L larger than L_nuc + L_grav. That only happens when a captured hole sits in the core of a star that looks ordinary and is partly powered by accretion, which is what the hypothesis claims.

The proof does not use the primordial origin of the hole. The bound holds for any captured, accreting hole, whenever it formed.

```lean
/-- Total mass of the holes lying within the core of star `s` at time `t`. -/
def coreMass (D : StellarData) (s : Fin D.nS) (t : ℝ) : ℝ :=
  ∑ b, Set.indicator {b | D.InCore s b t} (fun b => D.m b t) b

/-- Some star, at some time in its life, looks like a main sequence star, radiates strictly more
than its nuclear plus thermal power, and that missing power bounds from below the total mass of
the black holes in its core. -/
def Result (w : World) : Prop :=
  ∃ (s : Fin w.D.nS) (t : ℝ),
    t ∈ Set.Icc (w.D.birth s) (w.D.stop s) ∧ w.D.OrdinaryLooking s t ∧
      0 < w.D.L s t - (w.D.Lnuc s t + w.D.Lgrav s t) ∧
      w.D.kappa * (w.D.L s t - (w.D.Lnuc s t + w.D.Lgrav s t)) ≤
        4 * Real.pi * w.D.G * w.D.c * coreMass w.D s t
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH: NO.**
- **The quantifier is wrong.** The English starts "In some World", which reads as an existence claim. The Lean `Result` is a property of a given `w`, and the theorem is Hypothesis w → Result w. A reader of the English would think the existence of such a world had been shown, not that the result follows from the hypothesis.
- **"The modelling assumptions alone never make L larger than L_nuc + L_grav" is false as written.** The assumptions allow L > L_nuc + L_grav. They just don't force it.
- **"That only happens when a captured hole sits in the core of a star that looks ordinary…" is false.** Under the `energy` axiom, any hole in the core with L_acc > 0 produces missing power. The hole doesn't need to be captured at birth, the star doesn't need to look ordinary, and the hole doesn't need to be primordial. The English presents a sufficient condition as a necessary one.
- **"The missing power therefore sets how much hidden black-hole mass the core must hold" overstates the physics.** The bound comes from the `eddington` axiom, which was built into the model.

**FROM_WILD: NO.**
- **The inequality comes from the axioms alone.** κ·(L − L_nuc − L_grav) ≤ 4πGc·coreMass follows from `energy` + `eddington` + `kappa_pos` for every star at every time in its stellar phase. With no hole in the core, both sides are 0. Summing the Eddington limit over the core holes is the whole argument, and the hypothesis plays no part in it.
- **The hypothesis adds only two things, both used trivially.**
  - Strict positivity: one hole with L_acc > 0 that is in the core at t. Capture is used only to show the hole is in the core at t.
  - `OrdinaryLooking`, copied across unchanged.
- **The wild part is never used.** "Primordial" is not used at all, as the authors admit. "Captured at birth" only places the hole in the core at time t. The physically interesting claims are not involved: that the hole was a primordial black hole captured during star formation, that it survives inside a star that looks ordinary, and that it changes how the star evolves.
- **The Result is a restatement.** It says "some accretion power exists, and it is Eddington-limited". The physical inequality is the axiom.

**NOVELTY: KNOWN.**
- The Eddington luminosity L_E = 4πGcM_BH/κ is textbook. Read backwards, it gives the standard minimum black-hole mass for an observed accretion luminosity. Applying it to a sum of holes is just linearity.
- Bellinger et al. (2023) already treat the hole's luminosity in Hawking stars as limited by the Eddington luminosity (the smaller of a Bondi-type rate and L_E), so a hidden-mass bound from the missing luminosity is implicit in their framework.
- A 2026 paper (arXiv 2606.02726) notes that the Eddington limit only applies when the Bondi sphere is optically thick, which requires M_BH ≳ 5×10⁻¹³ M⊙. So the `eddington` axiom is not even unconditionally valid for the light primordial black holes this hypothesis is about.

**Search:** "Hawking stars accretion luminosity Eddington limit black hole mass lower bound Bellinger 2023". I did not find this exact inequality stated as a new result, but it is a direct use of a standard formula, so it adds nothing.

**Verdict:** don't keep it. It restates the modelling axioms, uses the hypothesis only to make a term positive, and the English overclaims.

Sources:
- [arXiv 2312.07647 – Is there a black hole in the center of the Sun?](https://arxiv.org/abs/2312.07647)
- [arXiv 2312.06782 – Solar evolution models with a central black hole (Bellinger et al.)](https://arxiv.org/html/2312.06782v1)
- [arXiv 2406.17052 – Sub-Chandrasekhar BHs and red stragglers via Hawking stars](https://arxiv.org/html/2406.17052v2)
- [arXiv 2606.02726 – Accretion of Primordial Black Holes in Stellar Interiors](https://arxiv.org/pdf/2606.02726)
