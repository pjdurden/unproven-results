# An antistar makes the Milky Way's gross baryon count exceed its net baryon number by at least 2

- Hypothesis: #63 Antistars exist in our galaxy ([file](../../hypotheses/063-antistars-exist-in-our-galaxy.md), [Lean](../../formal/H063.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [063-an-antistar-makes-the-milky-way-s-gross-baryon-count-exceed-try2.lean](063-an-antistar-makes-the-milky-way-s-gross-baryon-count-exceed-try2.lean)

## Result
Add up the signed baryon numbers B of all Milky Way sources to get the galaxy's net baryon number. Add up their absolute values |B| to get the gross amount of baryonic and antibaryonic material held in stars. If the hypothesis holds, the gross count exceeds the net number by at least 2:

Σ_{s in MW} (|B_s| − B_s) ≥ 2.

So anyone who estimates the galaxy's baryon content from its net baryon number undercounts the material that is actually there by at least two units. This is a strict, integer-sized gap, not a vanishing correction. The converse also holds: the inequality forces a Milky Way antistar born in an antimatter domain, so it is equivalent to the claim.

## How it follows from the hypothesis
1. The hypothesis gives a source s inside the Milky Way with B_s < 0.
2. Baryon number is an integer, so B_s ≤ −1, and |B_s| − B_s = −2B_s ≥ 2.
3. Every summand |B_t| − B_t is nonnegative, because B_t ≤ |B_t|.
4. A sum of nonnegative terms is at least any one of its terms (`Finset.single_le_sum`), so the total is at least 2.
5. (Converse) Suppose the total is at least 2 but no Milky Way source is an antistar. Then every Milky Way source has B ≥ 0, so every summand is 0 and the sum is 0, which is a contradiction. So some Milky Way source has B < 0. The `inherit` axiom (a star keeps the baryon-number sign of its birth domain) then gives η(origin s) < 0, which recovers the full hypothesis.

## Why the hypothesis is needed
In `plainWorld` the only star has B = 1, so |B| − B = 0 and the sum is 0 < 2. In any galaxy made only of ordinary matter, the net and gross baryon counts are exactly equal. The gap opens only when antibaryonic stars are present, and step 5 shows that the inequality forces a Milky Way antistar born in an antimatter domain.

```lean
open Classical in
/-- Gross minus net baryon number of the Milky Way's stellar sources:
`∑_{s in MW} (|B_s| - B_s)`. -/
def gapB (w : World) : ℤ :=
  ∑ s ∈ Finset.univ.filter (fun s => w.inMilkyWay s),
    (|w.baryonNumber s| - w.baryonNumber s)

/-- The gross baryon count of Milky Way stars exceeds its net baryon number by at least 2. -/
def Result (w : World) : Prop := 2 ≤ gapB w
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH:** The Lean `Result` is only the inequality Σ_{s∈MW}(|B_s| − B_s) ≥ 2, and the headline sentence states it correctly. The rest of the English write-up claims things that `Result` does not contain:
  - **The converse.** It says "the inequality forces a Milky Way antistar… so it is equivalent to the claim." Lean checked only Hypothesis → Result. The converse was not proved, and it depends on the `inherit` axiom.
  - **"Undercounts the material by at least two units" and "not a vanishing correction."** This is a physical reading that the formal statement does not support. In the toy model B_s is an abstract nonzero integer per star. In reality a star holds about 10⁵⁷ baryons, so a gap of 2 means nothing physically. The real gap would be 2·|B_antistar| ~ 10⁵⁷, and the model never ties B to mass.

  Because of these extra claims, the answer is NO.
- **FROM_WILD:** NO. The result is the identity |x| − x = 2·max(−x, 0) applied to one integer term, plus "a sum of nonnegative terms is at least each of its terms." The hypothesis supplies one term with B_s < 0, and nothing else is used:
  - The η / antimatter-domain conjunct plays no part.
  - The gamma-ray annihilation and accretion fields play no part.
  - Fermi or AMS-02 observables play no part.
  - "Patchy baryogenesis" plays no part.

  Any existential with a negative integer gives the same bound. The bound is close to a restatement of "some MW source has negative baryon number" in summed form, and the write-up itself admits this by calling it equivalent. It predicts nothing testable: no γ-ray luminosity, no antihelium flux, and no constraint on the antistar fraction.
- **NOVELTY:** I found no paper stating this "gross − net baryon gap ≥ 2" result. That is because it is a trivial bookkeeping identity, not a result anyone would publish. The real literature covers the net asymmetry η = (n_b − n_b̄)/n_γ and limits on the antistar fraction, e.g. f < 4·10⁻⁵ locally. Not finding it here means it is too trivial to appear, not that it is a new finding.
- **Verdict:** Not worth keeping.
- **Search:** "antistars gross versus net baryon number galaxy antimatter fraction |B| - B" (standard).

Sources:
- [Dupourqué et al. 2021, arXiv:2103.10073](https://export.arxiv.org/pdf/2103.10073)
- [Blinnikov, Dolgov, Postnov, arXiv:1409.5736](https://arxiv.org/pdf/1409.5736)
- [Antimatter in the Milky Way, arXiv:2112.15255](https://arxiv.org/pdf/2112.15255)
- [Primordial antimatter in the contemporary universe, arXiv:0707.0721](https://arxiv.org/pdf/0707.0721)
- [Antimatter constraints from gamma-ray astronomy, arXiv:1401.7258](https://arxiv.org/pdf/1401.7258)
- [arXiv:astro-ph/0702350](https://web3.arxiv.org/pdf/astro-ph/0702350v2)
- [arXiv:0712.1548](https://arxiv.org/pdf/0712.1548)
- [arXiv:astro-ph/9705045](https://arxiv.org/pdf/astro-ph/9705045)
- [arXiv:0806.4554](https://web3.arxiv.org/pdf/0806.4554)
