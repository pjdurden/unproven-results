# White-hole dark matter requires a universe older than 5120π·10^18 Planck times

- Hypothesis: #38 White-hole remnants are dark matter ([file](../../hypotheses/038-white-hole-remnants-are-dark-matter.md), [Lean](../../formal/H038.lean))
- Date: 2026-11-26
- Status: REJECTED
- Lean: [038-white-hole-dark-matter-requires-a-universe-older-than-5120-1-try3.lean](038-white-hole-dark-matter-requires-a-universe-older-than-5120-1-try3.lean)

## Result
In any world where the hypothesis holds, the universe today is older than the Hawking lifetime of a hole of 10^6 Planck masses:

t_univ > 5120 π · 10^18 · t_P ≈ 1.6 × 10^22 t_P.

Dark matter made of white-hole remnants cannot exist in a younger universe, however many primordial holes there are. The hypothesis never mentions the age of the universe. The bound comes from the claim that remnants carry a non-negligible share of the observed dark matter, read through the sum that defines ρ_rem.

## How it follows from the hypothesis
1. The hypothesis says ρ_DM/100 ≤ ρ_rem. Since ρ_DM > 0, this gives ρ_rem > 0, so ρ_rem ≠ 0.
2. ρ_rem is a finite sum over species. A finite sum that is not zero has a term that is not zero, so some species i < n contributes something other than zero.
3. Every term is an if-then-else whose else branch is 0. So for that species the condition holds, and in particular species i has evaporated: t_evap(i) < t_univ.
4. The modelling assumption `macroscopic` gives m0(i)/m_P ≥ 10^6. Cubing gives (m0(i)/m_P)^3 ≥ 10^18.
5. Multiplying by the positive constant 5120 π t_P gives t_evap(i) ≥ 5120 π t_P · 10^18. Combined with step 3, this gives the strict bound on t_univ.

## Why the hypothesis is needed
Without the hypothesis, nothing forces any species to have evaporated. Take the world `wNo` and change only the age to t_univ = t_P. All the structural conditions still hold, including macroscopic holes and non-negative densities. Here no hole has evaporated, ρ_rem = 0, and the bound fails because 5120 π · 10^18 > 1. The age bound only follows once you require a non-zero remnant share of dark matter, which is the wild claim.

```lean
/-- The present age of the universe exceeds the Hawking evaporation time of
a primordial hole of 10^6 Planck masses, the lightest macroscopic hole. -/
def Result (w : World) : Prop :=
  5120 * Real.pi * w.tP * 10 ^ 18 < w.tUniv
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**Match.** The English states exactly what `Result` says: t_univ > 5120π·10^18 t_P. The number is right: 5120π ≈ 1.6×10^4, so the bound is about 1.6×10^22 t_P. The line "dark matter made of white-hole remnants cannot exist in a younger universe" is only the contrapositive of Hypothesis → Result, so it adds no claim.

**From wild.** No. The proof uses none of the wild content: tunnelling into a white hole, Planck-scale mass, lifetime at least t_P(m0/m_P)^4, huge interior volume, zero cross-section. It uses only two things:
- ρ_rem > 0. By the *definition* of `rhoRem`, a nonzero remnant density requires some species with `evaporated i`. That is bookkeeping, not physics.
- The modelling assumption `macroscopic` (m0 ≥ 10^6 m_P), put in by hand, plus the standard Hawking lifetime formula.

So the Result reduces to "if some hole has finished evaporating, the universe is older than the evaporation time of the lightest hole allowed." That is a tautology of the setup. Any hypothesis of the form "some evaporated holes leave any remnant at all" would give the same bound, whether the remnants are white holes, stable Planck relics or anything else. The constant 10^18 is just the arbitrary 10^6 cutoff cubed, not a prediction. The "why the hypothesis is needed" counterexample only shows that a nonzero remnant density is needed. It does not show that the white-hole content is.

**Physical value.** None. The real age of the universe is about 8×10^60 t_P, so the bound is satisfied by 38 orders of magnitude and constrains nothing. The physically meaningful version is a constraint on *mass*, not age: only primordial holes lighter than about 5×10^14 g have evaporated by today. That is textbook primordial-black-hole physics (Hawking, Carr). Rovelli and Vidotto already assume their remnants come from small holes produced around reheating, which is lifetime-consistent with that.

**Searches.** I ran one web search: "Rovelli Vidotto white hole remnants dark matter primordial black holes evaporated before today mass bound". It returned the source papers and a later critique. None state this age bound explicitly, but the underlying fact (remnants require holes that have already evaporated, i.e. a standard PBH evaporation mass/time cutoff) is basic to the scenario and standard in PBH literature. Marked KNOWN.

**Verdict:** discard.

Sources:
- [arXiv:1805.03872, Rovelli & Vidotto, Small black/white hole stability and dark matter](https://arxiv.org/abs/1805.03872v2)
- [arXiv:1804.04147, White-hole dark matter and the origin of past low-entropy](https://arxiv.org/abs/1804.04147v3)
- [arXiv:2101.01949, Closer look at white hole remnants](https://ar5iv.labs.arxiv.org/html/2101.01949)
- [arXiv:1805.03224, Pre-big-bang black-hole remnants as dark matter](https://arxiv.org/abs/1805.03224v2)
