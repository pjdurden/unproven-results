# A surviving antimatter domain forces a gamma-ray floor on the Milky Way's annihilation luminosity

- Hypothesis: #63 Antistars exist in our galaxy ([file](../../hypotheses/063-antistars-exist-in-our-galaxy.md), [Lean](../../formal/H063.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [063-a-surviving-antimatter-domain-forces-a-gamma-ray-floor-on-th-try2.lean](063-a-surviving-antimatter-domain-forces-a-gamma-ray-floor-on-th-try2.lean)

## Result

Suppose every star in the Milky Way accretes ordinary interstellar matter at a rate of at least Ṁ. Add up the annihilation gamma-ray luminosity of all Milky Way stars that were born in primordial domains with negative baryon asymmetry (η < 0). That total is at least 2 f Ṁ c².

In other words, a galaxy-wide floor on accretion becomes a lower bound on the gamma rays that can be traced back to surviving antimatter domains from the Big Bang. Read the other way, any measured upper limit L on that domain-traced gamma luminosity caps the accretion floor at Ṁ ≤ L / (2 f c²). This holds no matter how many stars the galaxy has or where they sit.

## How it follows from the hypothesis

1. The hypothesis gives a Milky Way star s₀ with baryon number below zero. Its birth domain has η < 0.
2. Because s₀ is made of antibaryons, the annihilation law gives L_γ(s₀) = 2 f Ṁ(s₀) c².
3. Every source's gamma luminosity is nonnegative. An antistar gives 2 f Ṁ c² with f > 0 and Ṁ ≥ 0, and an ordinary star gives 0.
4. s₀ is in the Milky Way and its birth domain has η < 0, so s₀ is one of the terms in the sum over stars from antimatter domains. Since every term is nonnegative (step 3), that sum is at least L_γ(s₀).
5. The accretion floor gives Ṁ ≤ Ṁ(s₀). Multiplying by 2 f c² ≥ 0 gives 2 f Ṁ c² ≤ L_γ(s₀). Combining with step 4 gives the bound.

## Why the hypothesis is needed

Take a galaxy with one ordinary star born in a matter domain (η = 1) that accretes 1 kg/s. No Milky Way star comes from an antimatter domain, so the domain-traced gamma luminosity is 0. But the accretion floor Ṁ = 1 would require at least 2 · 1 · 1 · c² > 0. So the Result fails.

The bound only holds because the hypothesis supplies both parts of the sum: an antimatter domain that survived (the η < 0 condition, which picks out which stars are summed) and an antistar from it inside the galaxy (which supplies the annihilating term).

```lean
open Classical in
/-- Total annihilation gamma-ray luminosity (W) of the Milky Way's sources that were born
in a primordial domain with negative baryon asymmetry. -/
def antiDomainGamma (w : World) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s => w.inMilkyWay s ∧ w.eta (w.origin s) < 0), w.gammaLum s

/-- Any galaxy-wide floor `Mdot` on the accretion rate of Milky Way stars forces the gamma-ray
luminosity traced to antimatter birth domains to be at least `2 f Mdot c²`. -/
def Result (w : World) : Prop :=
  ∀ Mdot : ℝ, (∀ s, w.inMilkyWay s → Mdot ≤ w.accretion s) →
    2 * w.gammaFrac * Mdot * lightSpeed ^ 2 ≤ antiDomainGamma w
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: I'd reject this. The Lean result says what the English says, but the bound comes from the model's own assumptions, not from the wild claim.

- **Match.** The English and the Lean `Result` agree. For any accretion floor Ṁ that every Milky Way star meets, the gamma luminosity summed over stars born in domains with η < 0 is at least 2fṀc². The "read the other way" remark, Ṁ ≤ L/(2fc²), is just algebra using f > 0. "No matter how many stars" is fine because the result has no condition on the number of stars. The title's "forces a floor" is a little grand, but it does not claim more than the Lean statement.

- **Where the bound really comes from.** All the physics is in the `annihilation` assumption written into `World`: an antistar's gamma luminosity is L_γ = 2fṀc², and an ordinary star's is 0. The hypothesis is used only to say that the sum has at least one term (one antistar in the galaxy). After that, "a sum of nonnegative terms is at least any one of its terms" plus "Ṁ ≤ Ṁ(s₀)" finishes the proof. So the result is that assumption applied to one star, then summed. Nothing about patchy baryogenesis or surviving domains contributes beyond supplying one example.

- **The η condition does no work.** The η < 0 part of the hypothesis is redundant: the `inherit` assumption already makes baryon number < 0 equivalent to η(origin) < 0. The section "Why the hypothesis is needed" only shows that a sum with no terms is 0. That is a non-emptiness condition, not a physical dependence on the hypothesis.

- **Only one star counts.** The bound is weak: it uses a single star even though the sum may contain many. It also adds nothing to what an observer would actually do. Fermi limits on antistars come from point-source fluxes and Bondi accretion, star by star.

- **Already in the literature.** Gamma rays from ordinary interstellar matter accreting onto an antistar, with luminosity proportional to accretion rate times c², is exactly the model Dupourqué, Tibaldo & von Ballmoos (2021) used to turn 14 Fermi candidates into upper limits on antistars.

- **Search.** I ran one web search: "antistars accretion interstellar matter annihilation gamma-ray luminosity Fermi Dupourque". It turned up the sources below.
  - https://arxiv.org/abs/2103.10073
  - https://physics.aps.org/articles/pdf/10.1103/Physics.14.s50
  - https://physicsworld.com/?p=94541
  - https://heasarc.gsfc.nasa.gov/docs/objects/heapow/archive/stars/antistars_fermi.html
