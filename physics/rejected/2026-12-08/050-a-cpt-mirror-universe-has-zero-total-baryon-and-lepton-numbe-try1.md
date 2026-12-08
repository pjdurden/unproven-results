# A CPT-mirror universe has zero total baryon and lepton number, and its scale factor and entropy arrow reverse before the Bang

- Hypothesis: #50 An anti-universe before the Big Bang ([file](../../hypotheses/050-an-anti-universe-before-the-big-bang.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [050-a-cpt-mirror-universe-has-zero-total-baryon-and-lepton-numbe-try1.lean](050-a-cpt-mirror-universe-has-zero-total-baryon-and-lepton-numbe-try1.lean)

## Result
If the hypothesis holds, three things follow.

1. **The scale factor is negative before the Bang.** For every conformal time τ < 0, a(τ) < 0. The universe before the Bang is the spatially reflected copy of ours.
2. **Time's arrow runs backward before the Bang.** On the branch τ ≤ 0, total entropy never increases as τ increases. Entropy is therefore highest far from the Bang on both sides. On the pre-Bang branch the second law points away from the Bang, which is the opposite direction to ours.
3. **The pair has zero total baryon and lepton number.** Take any matched pair of slices τ and −τ. The net baryon number density at τ is Σ_s B(s)·n_s(τ). Adding it to the same quantity at −τ gives exactly zero. The same holds for lepton number.

Point 3 is the surprising part. Our universe has a baryon and lepton excess. Whatever that excess is, the partner universe holds exactly the opposite excess at the mirrored time.

## How it follows from the hypothesis
1. **Scale factor.** Take τ < 0. Since −τ > 0, the World axiom gives a(−τ) > 0. The odd-scale-factor clause says a(−τ) = −a(τ), so a(τ) < 0.
2. **Entropy.** Take x ≤ y ≤ 0. Then 0 ≤ −y ≤ −x, so the second law on our side gives S(−y) ≤ S(−x). Entropy is mirror-symmetric, so this becomes S(y) ≤ S(x). So S is antitone on τ ≤ 0.
3. **Charge flips under reflection.** Let Q be any charge that changes sign under conj, such as baryon or lepton number.
   - The density clause turns Σ_s Q(s)·n_s(−τ) into Σ_s Q(s)·n_{conj s}(τ).
   - conj is an involution, so it permutes the species. Relabelling the sum gives Σ_s Q(conj s)·n_s(τ).
   - Using Q(conj s) = −Q(s), this equals −Σ_s Q(s)·n_s(τ).
   
   So the net charge density at −τ is minus the net charge density at τ.
4. **Totals cancel.** Adding the net charge densities at τ and −τ gives zero, for both baryon and lepton number.

## Why the hypothesis is needed
The World axioms put no constraint on entropy for τ < 0. Take the one-species world with a(τ) = τ and S(τ) = τ. It satisfies the second law on τ ≥ 0. But for entropy to be antitone before the Bang we would need S(0) ≤ S(−1), which here says 0 ≤ −1. That is false, so the Result fails.

The World axioms also don't link densities before the Bang to densities after it. Without the mirror relation, nothing forces the sign of a(τ) for τ < 0 or the cancellation of total charge.

```lean
/-- net charge density (for a charge assignment `q`) at conformal time τ -/
def netCharge (w : World) (q : Fin w.n → ℚ) (τ : ℝ) : ℝ :=
  ∑ s : Fin w.n, (q s : ℝ) * w.density s τ

def Result (w : World) : Prop :=
  (∀ τ : ℝ, τ < 0 → w.a τ < 0) ∧
  AntitoneOn w.entropy (Set.Iic 0) ∧
  (∀ τ : ℝ, netCharge w w.baryon τ + netCharge w w.baryon (-τ) = 0) ∧
  (∀ τ : ℝ, netCharge w w.lepton τ + netCharge w w.lepton (-τ) = 0)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The four conjuncts in Result line up with points 1–3 of the English. But the English adds claims that Result does not contain:
  - "The universe before the Bang is the spatially reflected copy of ours." Result only says a(τ) < 0. It says nothing about parity or spatial reflection.
  - "Entropy is highest far from the Bang on both sides." Result only gives antitone on τ ≤ 0. The τ ≥ 0 half comes from the World axiom, not from Result.
  - "Our universe has a baryon and lepton excess." Result has no such clause.
  - "Zero total baryon and lepton number" goes further than Result. Result only says the densities at matched slices τ and −τ cancel. It defines no total charge for the pair.
  - Calling point 3 "the surprising part" isn't earned. It is just the C-clause restated.
- **FROM_WILD:** Each conjunct of Result comes from one hypothesis clause plus a World axiom, with no further physics:
  - a odd + a_pos ⇒ a < 0 for τ < 0.
  - S even + the second law on τ ≥ 0 ⇒ S antitone on τ ≤ 0.
  - density(s, −τ) = density(conj s, τ) + conj an involution + B(conj s) = −B(s) ⇒ the net charge is odd in τ. This step is just relabelling a finite sum.

  So the hypothesis is used only as a definition. Result restates its three clauses in a slightly different form, and nothing about CPT-symmetric cosmology adds anything to it. The actual physics of BFT (the unique CPT-selected vacuum, the 4.8e8 GeV right-handed-neutrino dark matter, the neutrino-sector predictions) isn't modelled at all.
- **NOVELTY:** This is the paper's own premise. BFT describe the pre-Bang epoch as the CPT image of ours, a "universe/anti-universe pair", and their tetrad relation is e(−τ) = −e(τ). The sign flip of the scale factor across the Bang is also discussed explicitly in arXiv:2002.07550. The opposite matter–antimatter content of the two branches is the reason they call it an anti-universe. One web search confirmed this. It did not show the exact a(−τ) = −a(τ) equation, but that only affects wording.
- **Verdict:** Not worth keeping. It is a tautological unpacking of the hypothesis, and the English oversells it.

Sources:
- [arXiv:1803.08928 – CPT-Symmetric Universe](https://arxiv.org/pdf/1803.08928)
- [arXiv:1803.08930](https://arxiv.org/abs/1803.08930v2)
- [PRL 121, 251301 (ADS)](https://ui.adsabs.harvard.edu/abs/2018PhRvL.121y1301B/abstract)
- [arXiv:2002.07550 – CPT Symmetry in Projective de Sitter Universes](https://arxiv.org/pdf/2002.07550)
- [Physics World coverage](https://physicsworld.com/a/our-universe-has-antimatter-partner-on-the-other-side)
