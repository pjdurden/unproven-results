# A Milky Way antistar's whole birth domain is antimatter, and the domain's total gamma-ray output is 2f c² times its total accretion

- Hypothesis: #63 Antistars exist in our galaxy ([file](../../hypotheses/063-antistars-exist-in-our-galaxy.md), [Lean](../../formal/H063.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [063-a-milky-way-antistar-s-whole-birth-domain-is-antimatter-and-try2.lean](063-a-milky-way-antistar-s-whole-birth-domain-is-antimatter-and-try2.lean)

## Result
In every World where the hypothesis holds, there is a primordial domain r with η_r < 0 that has these properties:
1. at least one source born from r lies inside the Milky Way;
2. every source born from r has negative baryon number, whether it is inside the galaxy or not;
3. the summed gamma-ray luminosity of all sources born from r equals 2 f c² times their summed accretion rate:
   Σ_{origin s = r} L_γ(s) = 2 f c² · Σ_{origin s = r} Ṁ(s).

So one antistar in the galaxy fixes the matter/antimatter sign of every source that came from the same primordial patch. It also fixes a luminosity law for that whole population, with the gamma fraction f as its only parameter. The law can be tested by adding up the gamma-ray flux from all sources traced to the same domain.

## How it follows from the hypothesis
1. The hypothesis gives a Milky Way source s₀ with B(s₀) < 0 and η(origin s₀) < 0. Set r = origin s₀.
2. Take any source s with origin s = r. Then η(origin s) = η_r < 0. The reverse direction of `inherit` (baryon-number conservation) gives B(s) < 0. So every sibling of s₀ is an antistar, including siblings outside the Milky Way (lemma `siblings_anti`).
3. For each sibling, step 2 picks the antimatter branch of `annihilation`, which gives L_γ(s) = 2 f Ṁ(s) c².
4. Sum over the filtered set {s : origin s = r}. Pulling the constant 2 f c² out of the sum (`Finset.mul_sum`, then `Finset.sum_congr`) gives the equality for the whole domain.
5. s₀ is a member of r inside the Milky Way, and η_r < 0 comes from step 1.

## Why the hypothesis is needed
In `plainWorld` the only domain has η = 1 > 0. No domain has η_r < 0, so `Result` fails there. The converse also holds. If `Result` holds, take the Milky Way member s of r: clause 2 gives B(s) < 0, and origin s = r gives η(origin s) < 0, which is exactly the hypothesis (theorem `reverse`).

```lean
/-- Total gamma-ray luminosity of all sources born in primordial domain `r`. -/
def domainGamma (w : World) (r : Fin w.nReg) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s => w.origin s = r), w.gammaLum s

/-- Total accretion rate of ordinary matter onto all sources born in domain `r`. -/
def domainAccretion (w : World) (r : Fin w.nReg) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s => w.origin s = r), w.accretion s

/-- Some antimatter domain (η < 0) seeded a Milky Way star; every star it seeded is an
antistar, and the summed gamma-ray luminosity of its stars equals 2 f c² times their
summed accretion rate. -/
def Result (w : World) : Prop :=
  ∃ r : Fin w.nReg, w.eta r < 0 ∧
    (∃ s : Fin w.nSrc, w.inMilkyWay s ∧ w.origin s = r) ∧
    domainGamma w r = 2 * w.gammaFrac * lightSpeed ^ 2 * domainAccretion w r ∧
    ∀ s : Fin w.nSrc, w.origin s = r → w.baryonNumber s < 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match:** The English claim states the same things as `Result`: a domain with η_r < 0, at least one member inside the Milky Way, every member with B < 0, and Σ L_γ = 2f c² Σ Ṁ over the domain. The sentence about testing it against gamma-ray flux is commentary, not part of the claim.
- **Not from the wild part:** Both conclusions come from the model's own assumptions, not from the existence of antistars.
  - "Every sibling is an antistar" is just the reverse direction of the `inherit` assumption, applied to the domain picked out by the hypothesis.
  - The luminosity law is the `annihilation` assumption summed over a finite set, with the constant pulled out. Nothing in it goes beyond the per-star definition already written into the model.
  - The hypothesis is only used to name one domain r. The claim's own `reverse` theorem shows Result is equivalent to the hypothesis plus the assumptions, so it is a restatement with no new physics in it.
- **Known:** L_γ ∝ Ṁc² from ordinary matter accreting onto an antistar (Bondi-Hoyle accretion followed by p–p̄ annihilation) is the standard model that Dupourqué et al. (2021) use to turn Fermi-LAT sources into limits on antistars. The X-ray antistar paper (arXiv:2109.12699) uses the same picture. "Antistars come from antimatter domains, with the sign set by baryon-number conservation" is the basic premise of patchy-baryogenesis models. Adding up over a domain adds nothing new.
- **Search:** "antistar gamma-ray luminosity accretion annihilation Bondi rate Dupourque 2021". The search results confirm the Bondi-Hoyle + annihilation luminosity model but don't show the formula itself.
  - [arXiv:2103.10073](https://arxiv.org/abs/2103.10073)
  - [APS Physics summary](https://physics.aps.org/articles/pdf/10.1103/Physics.14.s50)
  - [ICRC 2021 slides (DESY)](https://video.desy.de/media/downloadAttachment/key/fbd042d5bb0cf8f1b8c4d666edfdb788/maid/126)
  - [arXiv:2109.12699](https://arxiv.org/pdf/2109.12699)
  - [PoS ICRC2021 613](https://pos.sissa.it/395/613)
  - [Physics World](https://physicsworld.com/?p=94541)
- **Verdict:** Not worth keeping.
