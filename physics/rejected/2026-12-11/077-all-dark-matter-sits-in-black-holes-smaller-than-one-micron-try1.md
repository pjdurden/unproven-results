# All dark matter sits in black holes smaller than one micron

- Hypothesis: #77 All dark matter is asteroid-mass black holes ([file](../../hypotheses/077-all-dark-matter-is-asteroid-mass-black-holes.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [077-all-dark-matter-sits-in-black-holes-smaller-than-one-micron-try1.lean](077-all-dark-matter-sits-in-black-holes-smaller-than-one-micron-try1.lean)

## Result
In any world where the hypothesis holds, two things are true:
1. The black holes whose Schwarzschild radius is below 10^-4 cm (one micron) hold the full dark-matter density.
2. Black holes with Schwarzschild radius of one micron or more hold zero mass density.

So every dark-matter black hole has an event horizon smaller than a bacterium. The setup on its own does not force this, because it allows primordial black holes of any mass that has not evaporated.

## How it follows from the hypothesis
1. **Size bound.** A black hole of mass M ≤ 10^23 g has r_s = 2GM/c^2 ≤ 2 · 6.674e-8 · 1e23 / (2.998e10)^2 ≈ 1.49e-5 cm. That is less than 1e-4 cm (lemma `rs_small`).
2. **The window sits inside the small set.** By step 1, every mass in the window [1e17, 1e23] g gives r_s < 1e-4 cm. A measure is monotone, so the hypothesis gives pbh{r_s < 1e-4} ≥ ρDM.
3. **Upper bound.** By `pbh_le_DM`, no set can hold more than ρDM. Together with step 2 this gives the equality in part 1.
4. **Nothing outside the window.** The window's measure equals ρDM, which is finite, and the total PBH density is at most ρDM. By `measure_compl`, the complement of the window has measure pbh(univ) - ρDM = 0.
5. **Large holes lie outside the window.** By step 1, a black hole with r_s ≥ 1e-4 cm must have mass above 1e23 g, so it lies in that complement. Its measure is therefore 0, which is part 2.

## Why the hypothesis is needed
Take `emptyWorld`, which has dark matter but no primordial black holes. There the PBH density with r_s < 1e-4 cm is 0, not ρDM = 1, so the Result fails. A world where PBHs heavier than 1e23 g carry the dark matter also meets every axiom of `World`, and it breaks part 2. Only the claim that all dark matter sits in the asteroid-mass window forces the mass into microscopic horizons.

```lean
/-- All PBH dark matter is in black holes with horizon below one micron, and
black holes with horizon of at least one micron carry no mass density. -/
def Result (w : World) : Prop :=
  w.pbh {M : ℝ | schwarzschildRadius M < 1 / 10 ^ 4} = ENNReal.ofReal w.ρDM ∧
  w.pbh {M : ℝ | 1 / 10 ^ 4 ≤ schwarzschildRadius M} = 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: Recommend discarding.

**Match.** Result says two things: black holes with r_s < 10⁻⁴ cm carry all of ρDM, and those with r_s ≥ 10⁻⁴ cm carry none. The English says the same. "Smaller than a bacterium" is loose but fine, since the true bound is about 0.15 µm. The claim that the setup alone doesn't force this is also correct: `emptyWorld` shows it, and so does a world where the dark matter sits in black holes heavier than 10²³ g.

**From wild.** It doesn't rest on the wild part. Result is the hypothesis restated in other units. r_s = 2GM/c² rises steadily with M, so "mass ≤ 10²³ g" turns directly into "r_s ≤ 1.49×10⁻⁵ cm". The rest is standard measure theory: monotonicity, the bound `pbh_le_DM`, and complements of a finite measure. Several things go unused:
- No physics of dark matter or black holes beyond the r_s formula.
- The evaporation axiom (`pbh_survive`) and Hawking lifetime play no part.
- The lower end of the window (10¹⁷ g) does no work.
- Neither does the cutoff of 10⁻⁴ cm, which is just a round number above 1.5×10⁻⁵.

Any mass window would give the same kind of result. This is a special case or restatement, not a consequence.

**Novelty.** Textbook. It is standard that asteroid-mass primordial black holes are between atom-sized and sub-micron. One source gives 10⁻¹³ m ≲ r_s ≲ 10⁻⁷ m across the window, and another gives r_s ≈ 1.485 Å × (M/10²⁰ g). These are just the Schwarzschild formula evaluated at each end of the window. Search used: "asteroid-mass primordial black holes Schwarzschild radius size 10^23 g micron".

Sources:
- [UNLV primordial black hole notes](https://www.physics.unlv.edu/~jeffery/astro/black_hole/black_hole_primordial.html)
- [arXiv:2409.04518 – PBHs in the Solar System](https://arxiv.org/pdf/2409.04518)
- [arXiv:2502.13332 – Primordial black holes review](https://arxiv.org/pdf/2502.13332)
- [Scientific American – dark matter black holes through the Solar System](https://www.scientificamerican.com/article/dark-matter-black-holes-could-fly-through-the-solar-system-once-a-decade/)
- [arXiv:2406.03114](https://arxiv.org/abs/2406.03114)
