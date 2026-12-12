# With about 1e32 species, the gravity-induced Weinberg neutrino mass exceeds 5 GeV

- Hypothesis: #71 10^32 particle species weaken gravity ([file](../../hypotheses/071-10-32-particle-species-weaken-gravity.md), [Lean](../../formal/H071.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [071-with-about-1e32-species-the-gravity-induced-weinberg-neutrin-try3.lean](071-with-about-1e32-species-the-gravity-induced-weinberg-neutrin-try3.lean)

## Result
Quantum gravity is generally expected to break global symmetries, and lepton number is one of them. So once the theory is cut off at Λ, nothing prevents the dimension-5 Weinberg operator (L H)(L H)/Λ from appearing with an order-one coefficient. That operator gives Majorana neutrinos a mass m_ν = v²/Λ, where v = 174 GeV is the Higgs vacuum expectation value. When Λ is the reduced Planck mass this is the familiar harmless value of about 1e-6 eV. The Result says that in any world satisfying the species hypothesis, the same estimate gives m_ν > 5 GeV. Direct and cosmological bounds put neutrino masses below about 1 eV, so the estimate is too large by roughly ten orders of magnitude. For the hypothesis to survive, an exact lepton-number or gauged discrete symmetry would have to forbid this operator. Ordinary gravitational effects alone would not be enough.

## How it follows from the hypothesis
1. The species bound together with `planck_val` gives Λ² · N = (1.22e19)².
2. Suppose Λ ≥ 6000 GeV. Then Λ² ≥ 6000².
3. The hypothesis gives N ≥ 1e31. Multiplying the two bounds gives Λ² · N ≥ 3.6e7 · 1e31 = 3.6e38.
4. But step 1 says Λ² · N = 1.4884e38. This contradicts step 3, so Λ < 6000 GeV. The exact bound is Λ ≤ 3.86 TeV.
5. So m_ν = 174²/Λ = 30276/Λ > 30276/6000 > 5 GeV. The sharper figure is m_ν ≥ 7.8 GeV.

## Why the hypothesis is needed
In the world with one species (N = 1), the cutoff is the full Planck mass, 1.22e19 GeV. The same formula then gives m_ν = 30276 / 1.22e19 ≈ 2.5e-15 GeV, or about 2.5e-6 eV. That is far below 5 GeV, so the Result fails there (`needs`). The large neutrino mass comes entirely from the huge species count lowering the cutoff from the Planck scale to the TeV scale.

```lean
/-- Majorana neutrino mass (GeV) from the dimension-5 Weinberg operator
`(L H)(L H) / Λ` with order-one coefficient, generated at the gravity cutoff `Λ`.
Here `v = 174` GeV is the Higgs vacuum expectation value. -/
def gravNuMass (w : World) : ℝ :=
  (174 : ℝ) ^ 2 / w.cutoff

/-- The gravity-induced neutrino mass exceeds 5 GeV. -/
def Result (w : World) : Prop :=
  5 < gravNuMass w
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** `Result w` is `5 < 174²/w.cutoff`. The English claim says that with about 1e32 species, the Weinberg-operator neutrino mass exceeds 5 GeV. That is the same statement for any world satisfying `Hypothesis`, and it claims no more. The physics paragraph about the operator being "too large by roughly ten orders of magnitude" is commentary and is not part of the formal claim.
- **FROM_WILD.** This is a NO, though a borderline one.
  - In a narrow sense the Result does depend on N ≥ 1e31: the N = 1 world fails.
  - But the hypothesis's own English text already says "Λ near 1 TeV." The Result is only the monotone map Λ ↦ v²/Λ applied to that stated consequence: Λ ≲ 3.9 TeV gives m ≳ 7.8 GeV.
  - The only physics that goes beyond the hypothesis is the assumption of an O(1) Weinberg coefficient at Λ. That assumption is written into the definition of `gravNuMass`. It is not derived from the species picture.
  - So the hypothesis is used as a numerical plug-in, which makes the Result a relabelled restatement of "the cutoff is about a TeV." It also says nothing specific to the species mechanism: any TeV-cutoff model (ADD, RS) gives the identical statement.
  - Steps 1–4 of the derivation only show Λ ≤ 3.86 TeV, and that is the hypothesis's headline claim itself.
- **NOVELTY: KNOWN.** The problem itself is old:
  - The dangerous (LH)(LH)/M operator with a TeV-scale fundamental scale is the standard objection to low-scale quantum gravity. It motivated Arkani-Hamed, Dimopoulos, Dvali and March-Russell to propose bulk right-handed neutrinos and lepton number broken only on distant branes ([hep-ph/9811448](https://arxiv.org/abs/hep-ph/9811448)).
  - Dvali and Redi treat neutrino masses directly within the many-species framework ([0905.1709](https://ar5iv.arxiv.org/html/0905.1709)).
  - Kovalenko, Päs and Schmidt examined lepton-number violation induced by TeV black holes in these theories ([1011.4915](https://www.arxiv.org/pdf/1011.4915)).
  - Ettengruber 2022 reviews neutrino physics in TeV-scale gravity, covering both ADD and many-species models ([PRD 106, 055028](https://scoap3-prod-backend.s3.cern.ch/media/files/72805/10.1103/PhysRevD.106.055028.pdf); [2206.00034](https://ar5iv.labs.arxiv.org/html/2206.00034)).
  - Seo 2025 ties the Weinberg operator to the species scale ([2501.02682](https://arxiv.org/abs/2501.02682)).
  - The "need an exact or gauged discrete symmetry" conclusion is the textbook response in this literature.
- **Searches run:**
  - "large number of species TeV quantum gravity Weinberg operator neutrino mass too large lepton number Dvali"
  - "Neutrino masses from large extra dimensions ... LLHH/M operator TeV"
- **Caveat.** The search snippet for hep-ph/9811448 did not show the operator text itself. The attribution rests on its known abstract: it gets small Majorana masses by breaking lepton number on distant branes, despite having no scale above the TeV cutoff.
- **Verdict.** Don't keep it. It restates "Λ ~ TeV," it is known, and it isn't specific to the species hypothesis.
