# A one percent dark branching requires a neutron decay mode with a light neutral dark particle and no visible baryon

- Hypothesis: #73 Neutrons decay into the dark ([file](../../hypotheses/073-neutrons-decay-into-the-dark.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [073-a-one-percent-dark-branching-requires-a-neutron-decay-mode-w-try3.lean](073-a-one-percent-dark-branching-requires-a-neutron-decay-mode-w-try3.lean)

## Result
Some decay mode of the free neutron has a nonzero rate and has both of these properties:

1. It produces a dark particle that has no electric charge and is lighter than the neutron (939.565 MeV).
2. None of its visible products has positive baryon number.

A detector that sees only Standard Model particles would therefore see one whole unit of baryon number disappear in that mode. The model assumes baryon number conservation only for decays where every product is visible, so this is allowed. A nonzero dark branching means it actually happens.

## How it follows from the hypothesis
1. **The dark rate is nonzero.** The hypothesis gives `darkRate / totalRate ≥ 1/200 > 0`. If `darkRate` were 0, the ratio would be 0.
2. **A dark mode with positive rate exists.** Suppose every dark final state had rate ≤ 0. Rates are nonnegative, so all of them would be exactly 0. The indicator-weighted function summed in `darkRate` would then be zero everywhere, and its `tsum` would be 0. That contradicts step 1. So some final state `s` has `rate s > 0` and is a dark decay: it contains a dark particle `i` and no proton.
3. **Every product is lighter than the neutron.** Energy conservation for `s` gives `Σ mass < neutronMass`. All masses are nonnegative, so no single product's mass can exceed the sum. In particular, `i` is lighter than the neutron.
4. **The dark particle is neutral.** This follows from `dark_neutral`.
5. **No visible product has positive baryon number.** Suppose a visible product `j` had `baryon j > 0`. By step 3, `j` is lighter than the neutron, so `light_baryon` forces `j = proton`. A dark decay contains no proton, so this is impossible. Every visible product has baryon number ≤ 0.

## Why the hypothesis is needed
Take the sample world with dark branching 0. Its only decay mode with positive rate is ordinary beta decay, `p e ν̄`. That mode contains no dark particle, so `Result` fails. The constraints in the `World` structure on their own allow a neutron whose decays are all visible. Only the claim that a nonzero fraction of decays goes dark forces a light neutral dark state and an occurring mode in which visible baryon number disappears. The converse does not hold: a world with a tiny dark branching, such as 0.1 percent, satisfies `Result` but not the hypothesis.

```lean
/-- Some neutron decay mode with nonzero rate emits an electrically neutral dark particle
lighter than the neutron, while none of its visible products carries positive baryon
number: visible baryon number is lost in that mode. -/
def Result (w : World) : Prop :=
  ∃ s : Multiset (Fin w.n), 0 < w.rate s ∧
    (∃ i ∈ s, w.dark i ∧ w.charge i = 0 ∧ w.mass i < neutronMass) ∧
    ∀ j ∈ s, ¬ w.dark j → w.baryon j ≤ 0
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The formal claim in `Result` matches most of the English, but the English says more than `Result` in two places.
  - It says a detector "would see one whole unit of baryon number disappear." `Result` only guarantees that each visible product has baryon number ≤ 0. The model allows a visible antibaryon (`light_baryon` only restricts positive baryon number), so the visible loss could be more than one unit. "Exactly one unit" is not proved.
  - The title says a *one percent* dark branching "requires" this. The proof only uses darkBranching > 0, which the English itself admits in its last paragraph. The "one percent" framing is decorative.
  - Being strict, that makes it a NO.
- **From the wild part.** The hypothesis is used only to get "darkRate > 0, so some dark final state has positive rate." That step is a generic fact about nonnegative sums. Every remaining part of `Result` comes from modelling choices made inside `World` or the definitions:
  - The dark particle is neutral because of the axiom `dark_neutral`.
  - It is lighter than the neutron because of `energy_cons` plus nonnegative masses.
  - No visible product has positive baryon number because `DarkDecay` is defined to exclude the proton, and `light_baryon` says the proton is the only light visible baryon.
  - So `Result` just unpacks definitions and axioms written for this purpose. The physics of a roughly 1% dark rate does no work.
- **Novelty.** This is a standard point already made in Fornal & Grinstein 2018. Their dark decay channels (n → χγ, n → χe⁺e⁻, n → χφ) have a neutral dark final state with total mass in the window m_p − m_e < M_f < m_n. Baryon number is carried into the dark sector, which their later review frames as a "baryonic dark sector." Nothing new here.
- **Verdict.** Not worth keeping. It is a tautological unpacking of the model's axioms, its English slightly overstates `Result`, and the content is textbook-level within the cited literature.
- **Search:** one web search, for Fornal–Grinstein dark decay final-state mass window and baryon number. Sources:
  - [arXiv:1801.01124](https://arxiv.org/abs/1801.01124)
  - [ar5iv version](https://ar5iv.arxiv.org/html/1801.01124)
  - [Fornal–Grinstein review, arXiv:2007.13931](https://ar5iv.arxiv.org/html/2007.13931)
  - [arXiv:1802.08282](https://arxiv.org/pdf/1802.08282)
