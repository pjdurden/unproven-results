# White-hole dark matter hides at least 10^21 Planck volumes of interior per Planck mass of dark matter

- Hypothesis: #38 White-hole remnants are dark matter ([file](../../hypotheses/038-white-hole-remnants-are-dark-matter.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [038-white-hole-dark-matter-hides-at-least-10-21-planck-volumes-o-try2.lean](038-white-hole-dark-matter-hides-at-least-10-21-planck-volumes-o-try2.lean)

## Result
Add up the interior volume of the remnants left by every hole species that has finished evaporating, per unit of ordinary cosmic volume:

V_int = Σ over evaporated species of n_i · V_i

V_int must be at least 10^21 l_P^3 for every Planck mass of observed dark matter:

10^21 · l_P^3 · ρ_DM ≤ m_P · V_int.

So the observed dark-matter density puts a lower bound on how much space is hidden inside the remnants. The same steps also show that each remnant's average interior density is at most 10^-23 Planck densities. Each remnant has only Planck-scale mass, yet white-hole dark matter would be far more dilute inside than any ordinary form of matter.

## How it follows from the hypothesis
1. Every hole is macroscopic, so m0/m_P ≥ 10^6. Raising this to the fourth power gives (m0/m_P)^4 ≥ 10^24.
2. By the hypothesis, every evaporated species leaves a white hole. Its interior volume is at least (m0/m_P)^4 l_P^3, which is at least 10^24 l_P^3. Its mass is at most 10 m_P.
3. Putting these together for each evaporated species: remMass · 10^23 l_P^3 ≤ 10 m_P · 10^23 l_P^3 = m_P · 10^24 l_P^3 ≤ m_P · remVol. Multiplying by the non-negative number density n_i gives n_i · remMass_i · 10^23 l_P^3 ≤ m_P · n_i · remVol_i. If a species has not evaporated, both sides are 0.
4. Summing over species gives ρ_rem · 10^23 l_P^3 ≤ m_P · V_int. Here ρ_rem counts the surviving white-hole remnants of evaporated holes, and these are exactly the terms that are switched on in the left-hand sum.
5. The hypothesis says remnants are at least 1% of the dark matter, so ρ_DM/100 ≤ ρ_rem. That gives 10^21 l_P^3 ρ_DM = (ρ_DM/100) · 10^23 l_P^3 ≤ ρ_rem · 10^23 l_P^3 ≤ m_P · V_int.

## Why the hypothesis is needed
The bound depends on the parts of the claim that are specific to Rovelli and Vidotto: evaporation ends in a white hole, its interior volume grows like (m0/m_P)^4 while its mass stays at Planck scale, and these objects make up a real share of the dark matter. Ordinary Hawking evaporation that leaves nothing behind gives no interior volume at all. In the world `wNo`, the same macroscopic holes evaporate before today and leave no remnant. There V_int = 0, while 10^21 l_P^3 ρ_DM = 10^21 > 0, so the Result fails.

```lean
open Classical in
/-- Total interior volume, per unit cosmic volume, of the end-state objects of all
species that have finished Hawking evaporating. -/
def World.remInteriorVol (w : World) : ℝ :=
  ∑ i ∈ Finset.range w.n, if w.evaporated i then w.numDens i * w.remVol i else 0

/-- For every Planck mass of observed dark matter there are at least 10^21 Planck
volumes of hidden interior volume in evaporated-hole end states. -/
def Result (w : World) : Prop :=
  10 ^ 21 * w.lP ^ 3 * w.rhoDM ≤ w.mP * w.remInteriorVol
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH fails.** The English adds a second claim: each remnant's average interior density is at most 10^-23 Planck densities. `Result` says nothing about per-remnant density. It only bounds the summed interior volume V_int against ρ_DM. The density claim may well follow "by the same steps", but it is not what was formalized, so the English says more than `Result`.
- **FROM_WILD fails.** The result is just three of the hypothesis's own clauses multiplied together:
  - interior volume ≥ (m0/m_P)^4 l_P^3, which is ≥ 10^24 l_P^3 because of the `macroscopic` modelling assumption (m0 ≥ 10^6 m_P);
  - remnant mass ≤ 10 m_P;
  - remnants make up ≥ 1% of ρ_DM.

  That gives 10^24 / 10 / 100 = 10^21. Every constant in the conclusion is a number the formalizer chose (10^6, factor 10, 1%), and it comes back out as a volume-per-mass ratio. No physics is derived. It is the hypothesis's "huge interior, Planck mass" clause rescaled by the dark-matter fraction, so the hypothesis is used in a restating, instantiated way. The `wNo` counterexample only shows that a remnant is needed for nonzero remnant volume, which is trivial.
- **NOVELTY: the content is already in the literature.** Rovelli and Vidotto's central selling point is that Planck-mass white holes have huge interiors, with interior volume and lifetime scaling as about m0^4 in Planck units. They also estimate the density of remnants needed for dark matter: about one per 10^4 km³ locally. Combining those two gives "lots of interior volume per unit of dark-matter mass" directly. The specific number 10^21 is an artifact of the chosen bounds, not a finding. I did not retrieve the exact interior-volume formula from the 2024 review, but the scaling and the ratio idea are clearly in the existing papers. Searched: "Rovelli Vidotto white hole remnant dark matter interior volume m^4 Planck mass".
- **Verdict:** not worth keeping. It is decorative arithmetic on clauses the formalizer encoded, and the English overstates it.

Sources:
- [arXiv:1805.03872 (Rovelli–Vidotto, Small black/white hole stability and dark matter)](https://arxiv.org/abs/1805.03872v2)
- [arXiv:1804.04147 (White-hole dark matter and the origin of past low-entropy)](https://arxiv.org/abs/1804.04147v3)
- [ar5iv 1804.04147](https://ar5iv.arxiv.org/html/1804.04147)
- [arXiv:2407.09584 (Planck stars, White Holes, Remnants review)](https://arxiv.org/abs/2407.09584)
- [Closer look at white hole remnants (arXiv:2101.01949)](https://ar5iv.labs.arxiv.org/html/2101.01949)
