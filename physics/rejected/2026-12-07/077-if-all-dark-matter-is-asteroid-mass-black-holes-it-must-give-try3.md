# If all dark matter is asteroid-mass black holes, it must give off Hawking power at a guaranteed minimum rate, yet none of it can explode within 10^8 cosmic ages

- Hypothesis: #77 All dark matter is asteroid-mass black holes ([file](../../hypotheses/077-all-dark-matter-is-asteroid-mass-black-holes.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [077-if-all-dark-matter-is-asteroid-mass-black-holes-it-must-give-try3.lean](077-if-all-dark-matter-is-asteroid-mass-black-holes-it-must-give-try3.lean)

## Result
Assume all of the dark matter is primordial black holes with individual masses between 10^17 g and 10^23 g. Then two things follow.

1. **The dark matter must radiate.** A hole of mass M loses mass at the rate M/(3τ(M)), because its lifetime τ scales as M^3. Weight this rate by the number of holes per mass and multiply by c^2. The resulting Hawking power density P satisfies
   P ≥ ρ_DM · c^2 / (3 τ(10^23 g)).
   This lower bound is strictly positive. It works out to about 3.6 × 10^-24 erg s^-1 for every gram of dark matter.
2. **No hole is close to its final burst.** None of the dark matter is in holes whose total evaporation lifetime is shorter than 10^8 times the present age of the universe.

## How it follows from the hypothesis
1. The window [10^17, 10^23] is a measurable set. The mass inside it plus the mass outside it equals the total PBH mass, and that total is at most ρ_DM. The hypothesis says the window alone holds ρ_DM, which is finite. So the mass outside the window is zero, and almost every hole has a mass inside the window.
2. By step 1, the total PBH mass is exactly ρ_DM.
3. The lifetime has the form τ(M) = K·M^3 with K > 0. So τ is positive when M is positive, and it increases with M.
4. For every M in the window, τ(M) ≤ τ(10^23). So c^2/(3τ(M)) ≥ c^2/(3τ(10^23)). The power integrand is therefore at least a positive constant almost everywhere.
5. Integrating that constant over the measure and using the total from step 2 gives P ≥ ρ_DM · c^2/(3τ(10^23)).
6. A numerical check using π ≥ 3 shows τ(10^17) ≥ 10^8 · t_universe. By step 3, every hole in the window lives at least that long. So holes with shorter lifetimes must lie outside the window, and step 1 says they carry zero mass.

## Why the hypothesis is needed
Take a world with the same dark-matter density but no black holes. It satisfies every axiom of `World`. Its Hawking power is 0, but the lower bound ρ_DM · c^2/(3τ(10^23)) is strictly positive, so Result fails there.

The lower bound on power uses both parts of the claim:
- **"All of the dark matter"** makes the total PBH mass equal to ρ_DM.
- **"At most 10^23 g"** caps the lifetimes, so no hole's emission can be arbitrarily small.

The no-burst part uses the lower end of the window. Holes of 10^16 g, for example, survive to today but evaporate within 10^8 cosmic ages.

```lean
open MeasureTheory

/-- Hawking power density of the black-hole population (erg cm^-3 s^-1): a hole of
mass `M` loses mass at rate `M / (3 * lifetime M)` (since lifetime scales as `M^3`);
weighting by the number distribution `pbh / M` and multiplying by `c^2` gives this. -/
def hawkingPower (w : World) : ENNReal :=
  ∫⁻ M, ENNReal.ofReal (cLight ^ 2 / (3 * lifetime M)) ∂w.pbh

/-- The dark matter radiates at least `ρDM * c^2 / (3 * lifetime 1e23)`, and no dark
matter is in holes that evaporate within 1e8 ages of the universe. -/
def Result (w : World) : Prop :=
  ENNReal.ofReal (w.ρDM * (cLight ^ 2 / (3 * lifetime ((10 : ℝ) ^ 23)))) ≤ hawkingPower w ∧
  w.pbh {M : ℝ | 0 < M ∧ lifetime M < 10 ^ 8 * tUniverse} = 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English says what Result says. Conjunct 1 is the power lower bound ρ_DM·c²/(3τ(10²³)). Conjunct 2 says no mass sits in holes with lifetime below 10⁸·t_U. I checked the numbers. τ(10²³ g) ≈ 8.4×10⁴³ s, so c²/(3τ) ≈ 3.6×10⁻²⁴ erg s⁻¹ g⁻¹, which matches the English. τ(10¹⁷ g) ≈ 8.4×10²⁵ s, which is more than 10⁸·t_U ≈ 4.35×10²⁵ s, so the "no burst" margin holds. The word "explode" in the title is a bit loose; the body says "evaporate."
- **FROM_WILD: NO.** The result only does bookkeeping on the mass window. Any PBH measure whose mass lies in [10¹⁷, 10²³] g gets both conjuncts from two things: the modelling formula τ ∝ M³ is monotone, and integrating a constant gives the total mass. The physics claim, that black holes this heavy make up the dark matter, adds nothing. "All of the dark matter" only sets the constant (total mass = ρ_DM). The lifetime formula is a modelling assumption, not part of the hypothesis. Conjunct 2 just restates "M ≥ 10¹⁷ g" as a lifetime using the same formula. The counterexample (a world with no PBHs) only shows the bound depends on how much mass is present. It does not show anything depends on the wild part. This is a special case of the hypothesis, pushed through a monotone function.
- **NOVELTY: KNOWN.** Every PBH in this window emits Hawking radiation and outlives the universe by many orders of magnitude. That is textbook (Carr et al.), and the lower edge near 10¹⁷ g is set exactly by gamma-ray and X-ray limits on this emission. The search found the window described as bounded below by Hawking-radiation constraints, and gamma-ray limits for M ≲ 10¹⁷ g. It found no specific "minimum emission lifetime" figure, but the bound comes straight from the standard evaporation-time formula.
- **Verdict:** Don't keep it. The proof is correct but trivial: it is window arithmetic on a fixed formula, and the physics is already standard.

Sources:
- [X-ray and gamma-ray limits on PBH abundance from Hawking radiation (1906.10113)](https://arxiv.org/pdf/1906.10113)
- [Constraining PBH masses with the isotropic gamma ray background (1906.04750)](https://arxiv.org/pdf/1906.04750)
- [Revisiting constraints with the isotropic gamma ray background (2112.15463)](https://arxiv.org/pdf/2112.15463)
- [A brief review on PBHs as dark matter (2103.12087)](https://arxiv.org/pdf/2103.12087)
- [Primordial Black Holes review (2502.15279)](https://arxiv.org/pdf/2502.15279)
- [arXiv 2402.17823](https://www.arxiv.org/pdf/2402.17823)
