# Asteroid-mass PBH dark matter consists entirely of sub-micron, super-nuclear black holes that outlive 10^8 cosmic ages

- Hypothesis: #77 All dark matter is asteroid-mass black holes ([file](../../hypotheses/077-all-dark-matter-is-asteroid-mass-black-holes.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [077-asteroid-mass-pbh-dark-matter-consists-entirely-of-sub-micro-try1.lean](077-asteroid-mass-pbh-dark-matter-consists-entirely-of-sub-micro-try1.lean)

## Result
Suppose all dark matter is in primordial black holes of 1e17 to 1e23 g. Then the whole dark-matter density, with nothing left over, is held in black holes that meet all three of these conditions:
1. Each Schwarzschild radius is larger than 1e-12 cm, which is bigger than an atomic nucleus.
2. Each Schwarzschild radius is smaller than 1e-4 cm, which is less than one micron.
3. Each Hawking lifetime is more than 10^8 times the present age of the universe.

So the dark matter is a fixed population of objects between nuclear and micron size. None of it will evaporate within a hundred million Hubble times.

## How it follows from the hypothesis
1. Upper bound: the PBH density in any set is at most the total PBH density. The axiom `pbh_le_DM` caps that total at ρ_DM.
2. Lower radius bound: if M ≥ 1e17 g, then 2GM/c² ≥ 2G·1e17/c² ≈ 1.48e-11 cm, which is more than 1e-12 cm. This uses the positivity of c² and G and one numerical comparison.
3. Upper radius bound: if M ≤ 1e23 g, then 2GM/c² ≤ 1.48e-5 cm, which is less than 1e-4 cm.
4. Lifetime bound: if M ≥ 1e17 g, then M³ ≥ 1e51. With π > 3 this gives 5120πG²M³ > 3·5120·G²·1e51 ≈ 6.8e40. That is larger than 1e8 · t_U · ħc⁴ ≈ 3.7e40, so the lifetime is more than 10^8 t_U.
5. Steps 2 to 4 show that the interval [1e17, 1e23] lies inside the target set. Because a measure is monotone, ρ_DM = pbh([1e17, 1e23]) ≤ pbh(target set). Together with step 1, the two sides are equal.

## Why the hypothesis is needed
Take a world with no PBHs (`emptyWorld`). There the PBH density in the target set is 0, but ρ_DM = 1, so the Result fails. The World axioms alone therefore do not imply the Result. It needs the hypothesis that the whole dark-matter density sits in the asteroid-mass window.

```lean
/-- The set of black-hole masses whose Schwarzschild radius lies strictly between
1e-12 cm and 1e-4 cm and whose Hawking lifetime exceeds 10^8 ages of the universe. -/
def subMicronLongLived : Set ℝ :=
  {M : ℝ | 1 / (10 : ℝ) ^ 12 < schwarzschildRadius M ∧
    schwarzschildRadius M < 1 / (10 : ℝ) ^ 4 ∧
    (10 : ℝ) ^ 8 * tUniverse < lifetime M}

def Result (w : World) : Prop :=
  w.pbh subMicronLongLived = ENNReal.ofReal w.ρDM
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The three numerical conditions in the English match `subMicronLongLived`, and "the whole dark-matter density, with nothing left over" matches `pbh(target) = ofReal ρDM`. Two parts of the English go beyond what the Result says:
  - "So the dark matter is a fixed population" is physical interpretation. The Result says nothing about time evolution, accretion or mergers. It only says where a static measure puts its mass.
  - The headline "consists entirely of … black holes" says more than the Result. The Result only says the PBH measure on that set equals ρDM. It does not say the dark matter is made of those objects in any stronger sense than the Hypothesis already does.
  
  These additions are small, but if I'm unsure I answer NO, so it's NO.
- **FROM_WILD.** The Result is a weaker restatement of the Hypothesis. The proof is:
  - three one-line calculations showing that the interval [1e17, 1e23] g sits inside the target set (r_s = 2GM/c² gives about 1.5e-11 to 1.5e-5 cm, and τ ∝ M³);
  - then the measure on the larger set is at least as big (monotonicity), and the cap `pbh_le_DM` gives equality.
  
  None of the physics about dark matter does any work. Any measure holding all of ρDM inside [1e17, 1e23] gives the same conclusion. The Result just turns the mass window into radius and lifetime ranges with the textbook formulas. It is the Hypothesis plus unit conversion, not a consequence of the wild part.
- **NOVELTY.** These are standard textbook facts about the asteroid-mass window:
  - Lifetime is roughly 200 τ_U × (M/10^15 g)³, so a 1e17 g hole lasts about 2e8 τ_U, the same 10^8 bound the Result uses.
  - Hawking evaporation only matters below about 5e14 g.
  - The Schwarzschild radii follow directly from r_s ≈ 1.5e-28 cm × (M/g).
  
  The Result tells no one in the field anything new. Verdict: not worth keeping.

Sources:
- [Gorton & Green, "How open is the asteroid-mass PBH window?" arXiv:2403.03839](https://arxiv.org/html/2403.03839v2)
- [arXiv:2010.04797](https://arxiv.org/abs/2010.04797)
- [arXiv:2206.02672](https://arxiv.org/abs/2206.02672)
- [BlackHawk, arXiv:2012.12902](https://arxiv.org/pdf/2012.12902)
- [SciPost Phys. 17, 032](https://scipost.org/SciPostPhys.17.2.032/pdf)
