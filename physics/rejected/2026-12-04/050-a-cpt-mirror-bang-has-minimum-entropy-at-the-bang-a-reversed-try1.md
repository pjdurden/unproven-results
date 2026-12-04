# A CPT-mirror Bang has minimum entropy at the Bang, a reversed arrow of time before it, and opposite baryon and lepton charge on the far side

- Hypothesis: #50 An anti-universe before the Big Bang ([file](../../hypotheses/050-an-anti-universe-before-the-big-bang.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [050-a-cpt-mirror-bang-has-minimum-entropy-at-the-bang-a-reversed-try1.lean](050-a-cpt-mirror-bang-has-minimum-entropy-at-the-bang-a-reversed-try1.lean)

## Result
Assume the universe is a CPT-symmetric pair about the Bang. Then:
1. The Bang has the lowest entropy of any conformal time: S(0) ≤ S(τ) for every τ, including τ < 0.
2. Before the Bang, entropy never increases as τ increases toward the Bang. It is antitone on τ ≤ 0. So, measured in τ, the arrow of time on the far side points backward.
3. The net baryon density B(τ) = Σ_s B_s n_s(τ) is odd: B(-τ) = -B(τ). The net lepton density is odd in the same way. If our side has a baryon excess, the mirrored epoch has an antibaryon excess of the same size.
4. The conformal scale factor is strictly negative at every time before the Bang.

## How it follows from the hypothesis
1. **Reversed arrow.** Take x ≤ y ≤ 0. Then 0 ≤ -y ≤ -x, so the second law on our side gives S(-y) ≤ S(-x). Mirror symmetry of entropy turns this into S(y) ≤ S(x). So S is antitone on (-∞, 0].
2. **Minimum at the Bang.** If τ ≥ 0, the second law gives S(0) ≤ S(τ). If τ < 0, step 1 gives S(0) ≤ S(τ).
3. **Charge flip.** This is a general lemma for any charge q with q(conj s) = -q(s). By the density part of the hypothesis, Σ q_s n_s(-τ) = Σ q_s n_{conj s}(τ). Since conj is an involution, it is a bijection of the species, so the sum can be reindexed by s ↦ conj s. That gives Σ q_{conj s} n_{conj conj s}(τ) = Σ (-q_s) n_s(τ) = -Σ q_s n_s(τ). Baryon number and lepton number both follow the CPT sign rule, so the lemma applies to each.
4. **Negative scale factor.** For τ < 0, oddness of a gives a(τ) = -a(-τ). Also a(-τ) > 0 because -τ > 0.

## Why the hypothesis is needed
The World only gives a second law for τ ≥ 0. Take a universe with entropy S(τ) = τ and everything else as in the toy model. It obeys every World axiom, but its entropy keeps falling as you go back past the Bang: S(-1) = -1 < S(0). So clause 1 fails. Only the mirror condition on entropy makes the Bang an entropy minimum and reverses the arrow of time on the other side. In the same way, nothing in World ties the pre-Bang densities to the post-Bang ones. Without the hypothesis, the charge flip and the sign of a before the Bang are unconstrained.

```lean
/-- Net density of an additive charge `q` (baryon number, lepton number, ...) at conformal time τ. -/
def charge (w : World) (q : Fin w.n → ℚ) (τ : ℝ) : ℝ :=
  ∑ s : Fin w.n, (q s : ℝ) * w.density s τ

def Result (w : World) : Prop :=
  (∀ τ : ℝ, w.entropy 0 ≤ w.entropy τ) ∧
  AntitoneOn w.entropy (Set.Iic 0) ∧
  (∀ τ : ℝ, charge w w.baryon (-τ) = - charge w w.baryon τ) ∧
  (∀ τ : ℝ, charge w w.lepton (-τ) = - charge w w.lepton τ) ∧
  (∀ τ : ℝ, τ < 0 → w.a τ < 0)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match:** The English claims match Result's five conjuncts one for one: S(0) ≤ S(τ) for every τ; S is antitone on (−∞, 0]; net baryon density is odd; net lepton density is odd; a(τ) < 0 for τ < 0. A few phrases are interpretation rather than claims: "arrow of time points backward", "antibaryon excess of the same size" and "is a mirror". Result supports each of them exactly. "Of the same size" is just oddness. Nothing extra is claimed.
- **From the wild part:** NO, because Result restates the hypothesis's definitions and adds no physics.
  - Clause 5 is the oddness of `a` (Hypothesis clause 1) combined with the modelling axiom `a_pos`.
  - Clauses 1–2 are the evenness of entropy (Hypothesis clause 3) applied to `second_law` on [0, ∞). The modeller wrote the "reversed arrow" into the hypothesis as S(−τ) = S(τ), so getting it back out is just reflecting a monotone function.
  - Clauses 3–4 combine the density mirror (Hypothesis clause 2) with the World axioms `conj_invol`, `baryon_conj` and `lepton_conj`. Reindexing a finite sum by an involution is a one-line fact. The CPT sign rules come from the World, not from the wild claim.
  - The actually wild, physical content of BFT is not touched: the CPT-selected vacuum, the ~4.8×10⁸ GeV right-handed-neutrino dark matter, and the neutrino-sector predictions. The Lean "Hypothesis" is a symmetry ansatz built so these consequences fall out. In effect it is a special case of "f even/odd + known behaviour on one half-line ⇒ known behaviour on the other half-line".
  - The "Why the hypothesis is needed" counterexamples only show that the World axioms alone don't fix the τ < 0 branch. That is trivially true and doesn't make the derivation substantive.
- **Novelty:** All four conclusions are stated in the source papers themselves.
  - arXiv:1803.08928 says CPT forces the conformal scale factor to be odd, a(−τ) = −a(τ), and that the arrow of time points away from the Bang in both directions.
  - The companion paper arXiv:1803.08930 describes the pre-Bang universe as the CPT (antimatter) reflection and discusses the matter–antimatter asymmetry in that setting.
  - Boyle–Turok 2021 (arXiv:2109.06204) develops the entropy/arrow-of-time reading further.
  - Search used: "Boyle Finn Turok CPT-symmetric universe scale factor odd a(-τ) = -a(τ) entropy arrow of time antimatter".
- **Verdict:** Not worth keeping. It is a correct but trivial unpacking of a symmetry assumption, and every conclusion is already in the source.

Sources:
- [CPT-Symmetric Universe (arXiv:1803.08928)](https://arxiv.org/pdf/1803.08928)
- [CPT-Symmetric Universe, Edinburgh copy (CORE)](https://core.ac.uk/download/334960649.pdf)
- [The Big Bang, CPT, and neutrino dark matter (arXiv:1803.08930)](https://arxiv.org/abs/1803.08930v2)
- [Two-Sheeted Universe, Analyticity and the Arrow of Time (arXiv:2109.06204)](https://arxiv.org/pdf/2109.06204)
