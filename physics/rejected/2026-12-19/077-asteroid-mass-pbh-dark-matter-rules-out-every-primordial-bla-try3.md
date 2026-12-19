# Asteroid-mass PBH dark matter rules out every primordial black hole heavier than 1e23 g or lighter than 1e17 g

- Hypothesis: #77 All dark matter is asteroid-mass black holes ([file](../../hypotheses/077-all-dark-matter-is-asteroid-mass-black-holes.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [077-asteroid-mass-pbh-dark-matter-rules-out-every-primordial-bla-try3.lean](077-asteroid-mass-pbh-dark-matter-rules-out-every-primordial-bla-try3.lean)

## Result
Suppose all of the dark matter is primordial black holes with masses between 1e17 g and 1e23 g. Then the PBH mass density outside that window is exactly zero:
- **No PBHs heavier than 1e23 g.** So there are no planetary-mass PBHs, and the disputed HSC planetary-mass lensing signal cannot come from PBHs. There are no stellar-mass PBHs either, so no LIGO/Virgo merger can involve a primordial black hole.
- **No PBHs lighter than 1e17 g.** This covers every PBH light enough to be evaporating noticeably, or exploding, today.

The conclusion depends on the PBHs being *all* of the dark matter. If they were only part of it, other PBH populations could exist outside the window.

## How it follows from the hypothesis
1. The window A = [1e17, 1e23] is a closed set, so it is measurable. The total PBH density therefore splits in two: pbh(A) + pbh(Aᶜ) = pbh(everything).
2. The hypothesis gives pbh(A) = ρ_DM. Substituting, ρ_DM + pbh(Aᶜ) = pbh(everything).
3. PBHs are part of the dark matter, so pbh(everything) ≤ ρ_DM. With step 2 this gives ρ_DM + pbh(Aᶜ) ≤ ρ_DM + 0.
4. ρ_DM is a finite real density, so it cancels from both sides in the extended non-negative reals. That leaves pbh(Aᶜ) ≤ 0, so pbh(Aᶜ) = 0.
5. The masses above 1e23 g and the masses below 1e17 g are both subsets of Aᶜ. Measure is monotone, so both have zero PBH density.

## Why the hypothesis is needed
Take a world where all of the dark matter is PBHs of mass 1e30 g. This world satisfies every rule of the model:
- **The holes survive.** The Hawking lifetime grows like M³, so their lifetime is at least the lifetime at 1e20 g, which already exceeds the age of the universe.
- **Their mass is positive.**
- **Their density does not exceed ρ_DM.**

In this world the PBH density above 1e23 g equals the full dark-matter density, not zero, so Result fails. The constraint is therefore not built into the model. It comes from the claim that the window holds all of the dark matter, together with the rule that PBHs cannot outweigh the dark matter.

```lean
open MeasureTheory

/-- No primordial black holes exist outside the asteroid-mass window: zero PBH
mass density above 1e23 g (planetary and stellar masses) and below 1e17 g. -/
def Result (w : World) : Prop :=
  w.pbh (Set.Ioi ((10 : ℝ) ^ 23)) = 0 ∧ w.pbh (Set.Iio ((10 : ℝ) ^ 17)) = 0
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** Result only says that the PBH measure is zero on (1e23, ∞) and on (−∞, 1e17). The English goes further than that. It says the HSC planetary-mass signal "cannot come from PBHs," that "no LIGO/Virgo merger can involve a primordial black hole," and that this "covers every PBH light enough to be evaporating noticeably, or exploding, today." Each of these needs physics the model doesn't contain: how lensing or mergers relate to the mass function, what HSC is sensitive to, and how mass relates to evaporation rate. "Zero density" also isn't the same as "zero objects." A measure-zero set says nothing about isolated holes or a sub-dominant population that the model treats as negligible. In the real field the bounds are on a fraction f_PBH, never an exact zero. So the English claims more than Result.
- **FROM_WILD:** The Result just restates the hypothesis. "All of the PBH-bounded dark matter sits in window A" plus the modelling rule pbh(univ) ≤ ρDM gives pbh(Aᶜ) = 0 by additivity of a finite measure. That is a one-line measure-theory fact: if μ(A) = μ(univ) < ∞, then μ(Aᶜ) = 0. None of the physics is used. The Hawking lifetime, the constants and the 1e17/1e23 endpoints play no part, and the same argument works for any set A and any numbers. The "why the hypothesis is needed" section only shows the Result isn't built into the World structure. That doesn't make the step any less trivial. In English it amounts to "if it's all in the window, none of it is outside the window."
- **NOVELTY:** Nothing here is new. The PBH literature treats asteroid-mass PBH dark matter as an f_PBH = 1 mass function concentrated in the window, and studies how far an extended mass function can leak outside it before evaporation or lensing bounds bite. That is a real question and a richer one than this Result: Gorton & Green find the window stays open unless the mass function is wider than expected, and the low-mass tail matters. The trivial "nothing outside" statement is implicit in every monochromatic analysis. One search, query "asteroid-mass primordial black holes all dark matter extended mass function constraints outside window LIGO":
  - [How open is the asteroid-mass PBH window? (Gorton & Green, arXiv:2403.03839)](https://arxiv.org/html/2403.03839v2)
  - [Same paper, SciPost Phys. 17, 032](https://scipost.org/SciPostPhys.17.2.032/pdf)
  - [PBH constraints for extended mass functions (Carr et al., arXiv:1705.05567)](https://arxiv.org/pdf/1705.05567)
  - [PBHs: constraints, potential evidence and prospects (arXiv:2601.06024)](https://arxiv.org/pdf/2601.06024)
  - [Disentangling the potential DM origin of LIGO's black holes (arXiv:1706.04947)](https://arxiv.org/pdf/1706.04947)
  - [PBHs as Dark Matter (Carr, Kühnel, Sandstad, arXiv:1607.06077)](https://arxiv.org/pdf/1607.06077)
- **Verdict:** Don't keep it. It's a tautology dressed in physics, and the English adds observational claims (LIGO, HSC, explosions) that the formal Result doesn't support.
