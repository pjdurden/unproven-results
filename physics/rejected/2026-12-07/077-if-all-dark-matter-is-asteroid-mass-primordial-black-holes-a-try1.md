# If all dark matter is asteroid-mass primordial black holes, all of it is in holes smaller than a micron that will last at least 10^8 more ages of the universe

- Hypothesis: #77 All dark matter is asteroid-mass black holes ([file](../../hypotheses/077-all-dark-matter-is-asteroid-mass-black-holes.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [077-if-all-dark-matter-is-asteroid-mass-primordial-black-holes-a-try1.lean](077-if-all-dark-matter-is-asteroid-mass-primordial-black-holes-a-try1.lean)

## Result
Suppose the dark matter is entirely primordial black holes of mass 1e17 to 1e23 g. Then all of the dark-matter density sits in black holes that meet two conditions at once:
- **Size:** each hole's Schwarzschild radius is at most 1e-4 cm (one micron, about the size of a bacterium).
- **Lifetime:** each hole's Hawking evaporation lifetime is at least 10^8 times the present age of the universe.

Put another way, the PBH mass function gives the set of black holes that are both sub-micron and stable over cosmic times a mass density exactly equal to the full dark-matter density. Holes that are larger, or that evaporate sooner, carry no dark-matter mass. So this dark matter is stable in practice: under Hawking evaporation it will not decay noticeably over a span 100 million times longer than the universe has existed so far.

## How it follows from the hypothesis
1. **Lifetime bound.** For M ≥ 1e17 g, the inequality 10^8 · t_U ≤ 5120 π G² M³ / (ħ c⁴) holds:
   - multiply both sides by ħ c⁴ > 0;
   - use M³ ≥ (1e17)³ and π ≥ 3;
   - an exact rational check finishes it (about 3.7e40 on the left versus 6.8e40 on the right).
2. **Size bound.** For M ≤ 1e23 g, the inequality 2GM/c² ≤ 1e-4 holds:
   - multiply both sides by c² > 0;
   - use 2GM ≤ 2G · 1e23;
   - a rational check finishes it (1.33e16 versus 8.99e16).
3. **Containment.** Steps 1 and 2 show that the mass window [1e17, 1e23] lies inside the "good" set: holes that are sub-micron and long-lived.
4. **Lower bound.** Because the measure is monotone, pbh(good) ≥ pbh([1e17, 1e23]). By the hypothesis, the right-hand side equals ρ_DM.
5. **Upper bound.** We also have pbh(good) ≤ pbh(ℝ) ≤ ρ_DM, because PBHs are part of the dark matter. The two bounds together give equality.

## Why the hypothesis is needed
In a world with no PBHs (the `emptyWorld`), the good set has measure 0. That is not equal to ρ_DM = 1, so the Result fails. The World axioms on their own only guarantee survival for the current age of the universe. They do not force any dark matter into black holes at all, and they say nothing about survival for 10^8 ages or about size. Both of those come entirely from the two ends of the hypothesised mass window: the lower end (1e17 g) gives the lifetime bound and the upper end (1e23 g) gives the size bound.

```lean
/-- Black holes no larger than a micron (Schwarzschild radius ≤ 1e-4 cm) whose
Hawking lifetime is at least 10^8 times the present age of the universe. -/
def goodSet : Set ℝ :=
  {M : ℝ | schwarzschildRadius M ≤ 1 / 10 ^ 4 ∧ 10 ^ 8 * tUniverse ≤ lifetime M}

/-- All of the dark-matter density is carried by sub-micron black holes that
survive at least 10^8 present ages of the universe. -/
def Result (w : World) : Prop :=
  w.pbh goodSet = ENNReal.ofReal w.ρDM
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH (NO).** The English says more than Result does, in three places.
  - The title says the holes "will last at least 10^8 *more* ages of the universe." Result only bounds the *total* Hawking lifetime below by 10^8·t_U. It says nothing about remaining lifetime.
  - The prose says the dark matter is "stable in practice," that it "will not decay noticeably," and that it won't decay over 10^8 cosmic ages. Those are physical claims, but the bound only holds inside the model. The `lifetime` formula, 5120πG²M³/(ħc⁴), is the textbook photon-only one with no greybody factors and no counting of other particle species. That formula puts the lower edge, 1e17 g, at about 1.9×10^8 t_U, which is why the 10^8 bound barely passes. The standard result is that a black hole of about 5×10^14 g lives exactly one age of the universe. Scaling as M³, a 1e17 g hole then lives about (200)³ ≈ 8×10^6 t_U. So with realistic emission, the "10^8 ages" headline is roughly an order of magnitude too strong at the bottom of the window. It is an artifact of the simplified formula, not a consequence of the hypothesis.
  - The size condition matches Result. At 1e23 g the Schwarzschild radius is about 1.5e-5 cm, comfortably under 1e-4 cm.
- **FROM_WILD (NO).** The proof is: the mass window [1e17, 1e23] is a subset of goodSet (just arithmetic at the two endpoints), then the measure is monotone, then sandwich against pbh_le_DM. The only part of the hypothesis it uses is the numeric bounds of the mass window. The wild claim, that PBHs make up *all* the dark matter, adds nothing beyond "a full-measure set maps into a superset." Result is the hypothesis restated with the window swapped for a superset defined by two textbook formulas. The proof never touches the physics that makes the hypothesis wild: formation, lensing, constraints. Change the bounds and the same template proves the same thing for any window.
- **NOVELTY (KNOWN).** It is standard textbook material that PBHs above about 5×10^14 g survive to today, and that asteroid-mass PBHs are far below micron size and live far longer than the universe. That is exactly why the window counts as "open" for dark matter. Sources:
  - [How open is the asteroid-mass PBH window? (arXiv:2403.03839)](https://arxiv.org/html/2403.03839v2)
  - [PBHs: constraints, potential evidence and prospects (arXiv:2601.06024)](https://arxiv.org/pdf/2601.06024)
  - [Primordial regular BHs as all the DM III (arXiv:2507.02396)](https://arxiv.org/pdf/2507.02396)
  - [arXiv:2402.17823](https://www.arxiv.org/pdf/2402.17823)
- **Verdict:** Discard. The derivation is trivially true, its 10^8 figure depends on the simplified model, and the result is well known.
