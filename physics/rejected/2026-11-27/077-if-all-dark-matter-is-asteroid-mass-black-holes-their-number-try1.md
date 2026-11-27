# If all dark matter is asteroid-mass black holes, their number density is pinned between ρDM/1e23 and ρDM/1e17 per cm^3

- Hypothesis: #77 All dark matter is asteroid-mass black holes ([file](../../hypotheses/077-all-dark-matter-is-asteroid-mass-black-holes.md), [Lean](../../formal/H077.lean))
- Date: 2026-11-27
- Status: REJECTED
- Lean: [077-if-all-dark-matter-is-asteroid-mass-black-holes-their-number-try1.lean](077-if-all-dark-matter-is-asteroid-mass-black-holes-their-number-try1.lean)

## Result
Let n be the number density of primordial black holes (PBHs). Each mass shell contributes its mass density divided by the black-hole mass, so n = ∫ (1/M) dρ_PBH(M). If the hypothesis holds, then

ρDM / 10^23 g ≤ n ≤ ρDM / 10^17 g.

The hypothesis only says where the dark matter's mass sits. This result turns that into how many black holes there are, with both an upper and a lower bound. For example, take a dark-matter density of about 7e-25 g/cm^3. The density of black holes is then between about 7e-48 and 7e-42 per cm^3. The upper bound needs more than the hypothesis itself. It also uses the fact that PBHs cannot hold more mass than the dark matter has. Together these rule out any mass hidden outside the window, including black holes that are very light and very numerous.

## How it follows from the hypothesis
1. Call the window S = [1e17, 1e23]. Mass in S plus mass outside S equals the total, and the total is at most ρDM. Under the hypothesis, the mass in S is exactly ρDM. Since ρDM is finite, the mass outside S must be zero (`compl_null`).
2. Lower bound. On S, 1/M ≥ 1e-23, and 1/M ≥ 0 everywhere. So the number density is at least the integral of 1e-23 times the indicator of S. That integral equals 1e-23 × (mass in S) = ρDM/1e23.
3. Upper bound. By step 1, almost every black hole (weighted by mass) has M in S. There 1/M ≤ 1e-17. So the number density is almost-everywhere bounded by the integral of 1e-17 times the indicator of S, which equals ρDM/1e17.

## Why the hypothesis is needed
Take the world with no PBHs (`emptyWorld`). The number density there is 0, but ρDM/1e23 > 0, so the lower bound fails. Without the hypothesis, the upper bound can fail too: dark matter could sit in PBHs much lighter than 1e17 g, as long as they are long-lived enough to survive.

```lean
open MeasureTheory

/-- Number density (cm^-3) of primordial black holes: mass density per unit
mass, integrated against 1/M. -/
def numberDensity (w : World) : ENNReal :=
  ∫⁻ M, ENNReal.ofReal (1 / M) ∂w.pbh

/-- The PBH number density lies between ρDM / 1e23 g and ρDM / 1e17 g. -/
def Result (w : World) : Prop :=
  ENNReal.ofReal (w.ρDM / 10 ^ 23) ≤ numberDensity w ∧
    numberDensity w ≤ ENNReal.ofReal (w.ρDM / 10 ^ 17)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches Result. Result says n = ∫(1/M) dρ_PBH lies between ρDM/1e23 and ρDM/1e17, and the English says the same. The worked example checks out: 7e-25/1e23 = 7e-48 and 7e-25/1e17 = 7e-42. The English correctly says the upper bound relies on the modelling field `pbh_le_DM`. The claim that the upper bound "can fail" without the hypothesis is only argued in words, not proven, but it doesn't change what Result says.
- **From the wild part: no.** Result is a basic fact about measures. If a measure of total mass ρ sits entirely on [a,b], then ∫(1/M) dμ lies between ρ/b and ρ/a. That holds for any interval and has nothing to do with black holes. The wild physics plays no part in the proof. The Hawking lifetime, the Schwarzschild radius and the `pbh_survive` field are never used. The only thing the proof takes from the hypothesis is "all the mass is in [1e17, 1e23]," and from there it is the bookkeeping identity "number density = mass density / mass," bounded at the ends of the window. Swap "PBHs" for "rocks" and it stays true. The physical content of the hypothesis (that dark matter really is PBHs, and that they survive) does nothing here.
- **Novelty: known.** n = ρ/M for a single PBH mass is standard. Tran et al. use it to estimate how many PBHs are in the solar system (about 1.4 × (M/1e18 g)⁻¹ within Jupiter's orbit). Extending it to a range of masses inside a window is the obvious generalisation, and it's a textbook bound. Searched: "primordial black hole dark matter number density n = ρDM / M asteroid mass window".
- **Verdict:** don't keep it. It's a true but trivial unit conversion dressed up in the hypothesis's mass window.

Sources:
- [Tran et al., PBHs in the Solar System (par.nsf.gov)](https://par.nsf.gov/servlets/purl/10631383)
- [arXiv:2409.04518](https://arxiv.org/pdf/2409.04518)
- [Gorton & Green, arXiv:2403.03839](https://arxiv.org/abs/2403.03839v1)
- [Tinyakov, arXiv:2406.03114](https://arxiv.org/abs/2406.03114)
- [Montero-Camacho et al., arXiv:1906.05950](https://arxiv.org/pdf/1906.05950)
