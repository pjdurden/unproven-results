# All dark matter would be black holes smaller than a micron that outlive the universe a hundred-million-fold

- Hypothesis: #77 All dark matter is asteroid-mass black holes ([file](../../hypotheses/077-all-dark-matter-is-asteroid-mass-black-holes.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-01
- Status: REJECTED
- Lean: [077-all-dark-matter-would-be-black-holes-smaller-than-a-micron-t-try1.lean](077-all-dark-matter-would-be-black-holes-smaller-than-a-micron-t-try1.lean)

## Result
If the hypothesis holds, all of the dark-matter density is carried by black holes that meet three conditions at once:
- their Schwarzschild radius is larger than 10⁻¹² cm, so bigger than an atomic nucleus;
- their Schwarzschild radius is smaller than 10⁻⁴ cm, so smaller than a micron;
- their Hawking lifetime is more than 10⁸ times the present age of the universe.

The hypothesis names a mass range in grams. This result restates it as physical size and as stability. The dark matter would be black holes between nuclear and bacterial size, and none of them would be close to evaporating.

## How it follows from the hypothesis
1. The Schwarzschild radius is linear in mass, r(M) = M·k with k = 2G/c² > 0 (`radius_eq`, `k_pos`).
2. Exact arithmetic gives 10¹⁷·k ≈ 1.5×10⁻¹¹ > 10⁻¹² and 10²³·k ≈ 1.5×10⁻⁵ < 10⁻⁴ (`k_lo`, `k_hi`). So every mass in [10¹⁷, 10²³] g has 10⁻¹² < r(M) < 10⁻⁴ (`radius_lo`, `radius_hi`).
3. The lifetime factors as M³·π·K with K = 5120G²/(ħc⁴) > 0 (`lifetime_eq`, `K_pos`).
4. With π ≥ 3, exact arithmetic gives (10¹⁷)³·3·K ≈ 8.0×10²⁵ s > 10⁸·t_U ≈ 4.35×10²⁵ s (`K_num`). Because M³ and π are monotone, every M ≥ 10¹⁷ g has lifetime(M) > 10⁸·t_U (`long_lived`).
5. Steps 2 and 4 show that the window [10¹⁷, 10²³] lies inside the set described in the Result. Measure monotonicity and the hypothesis then give ρ_DM = pbh(window) ≤ pbh(set).
6. The world axiom `pbh_le_DM` gives pbh(set) ≤ pbh(univ) ≤ ρ_DM. Antisymmetry gives equality.

## Why the hypothesis is needed
The world axioms allow a universe with no PBHs at all (`emptyWorld`). There the measure of the set is 0, while ρ_DM = 1, so the Result fails. A merely consistent PBH population does not make the dark matter sub-micron or ultra-long-lived. Only the claim that all dark matter sits in the asteroid-mass window does that. The converse does not hold. For example, black holes of 10¹⁶ g would satisfy the Result's size and lifetime conditions but lie outside the window.

```lean
/-- All dark matter is in black holes between nuclear and micron size whose Hawking
lifetime exceeds 10^8 times the age of the universe. -/
def Result (w : World) : Prop :=
  w.pbh {M : ℝ | (1 : ℝ) / 10 ^ 12 < schwarzschildRadius M ∧
      schwarzschildRadius M < (1 : ℝ) / 10 ^ 4 ∧
      (10 : ℝ) ^ 8 * tUniverse < lifetime M} = ENNReal.ofReal w.ρDM
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The headline and the three bullets agree with `Result`: 10⁻¹² cm < r_s < 10⁻⁴ cm (10⁻⁴ cm is 1 μm), and lifetime > 10⁸·t_U. But the English also makes a claim that is false. It says the converse fails because "black holes of 10¹⁶ g would satisfy the Result's size and lifetime conditions." With the file's own constants, lifetime(10¹⁷ g) ≈ 8.4×10²⁵ s. Lifetime grows as M³, so lifetime(10¹⁶ g) ≈ 8.4×10²² s, which is below 10⁸·t_U ≈ 4.35×10²⁵ s. A 10¹⁶ g hole fails the lifetime condition. The lower bound on mass actually comes from the lifetime condition (about 7–8×10¹⁶ g), not from the radius condition. So the English says more than the Result supports, and part of what it adds is wrong. Calling a 10⁻¹² cm radius "bigger than a nucleus" is also generous, since a heavy nucleus is about 10⁻¹² cm across.
- **FROM_WILD:** The Result is the hypothesis's own mass window written in other units. The steps are r_s = 2GM/c², which is linear in M, then t ∝ M³, then measure monotonicity, then the axiom `pbh_le_DM`. The physics content is only the textbook Schwarzschild and Hawking formulas applied to the endpoints 10¹⁷ and 10²³ g. Nothing depends on dark matter actually being PBHs: any measure that puts its full mass in the window satisfies the Result. The `emptyWorld` argument only shows the hypothesis is used at all. It does not show the Result is a real consequence. The Result is a restatement and a weaker one.
- **NOVELTY:** These numbers are standard in the PBH literature. Asteroid-mass PBHs have r_s from about 10⁻¹³ to 10⁻⁷ m (subatomic up to sub-micron). Holes above about 5×10¹⁴ g survive to today, and above about 10¹⁷ g evaporation is negligible. Search: "asteroid-mass primordial black holes 10^17 10^23 g Schwarzschild radius … lifetime". Sources: [arXiv:2601.05935](https://www.arxiv.org/pdf/2601.05935), [arXiv:2103.02815](https://arxiv.org/pdf/2103.02815), [arXiv:2502.04430](https://arxiv.org/pdf/2502.04430), [UNLV PBH notes](https://www.physics.unlv.edu/%7Ejeffery/astro/black_hole/black_hole_primordial.html), [arXiv:2409.01934](https://arxiv.org/pdf/2409.01934).
- **Verdict:** Not worth keeping. It is a unit conversion of the hypothesis, the facts are well known, and the English contains a numerically false converse claim.
