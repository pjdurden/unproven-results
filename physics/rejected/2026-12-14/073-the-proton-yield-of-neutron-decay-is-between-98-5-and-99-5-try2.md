# The proton yield of neutron decay is between 98.5% and 99.5%

- Hypothesis: #73 Neutrons decay into the dark ([file](../../hypotheses/073-neutrons-decay-into-the-dark.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [073-the-proton-yield-of-neutron-decay-is-between-98-5-and-99-5-try2.lean](073-the-proton-yield-of-neutron-decay-is-between-98-5-and-99-5-try2.lean)

## Result

Some neutron decays emit a proton (the channels the beam method counts). Call their share of all decays the proton yield, protonRate / totalRate. In every World satisfying the hypothesis, the proton yield is above 197/200 and at most 199/200. So more than 98.5% of neutron decays emit a proton, and at least 0.5% of them never do.

The Standard Model gives a proton in every decay, so its yield is exactly 1. The hypothesis is about the dark rate, which experiments cannot count directly. The Result is about protons, which experiments can count. The link between the two is not a definition. It comes from the conservation laws in `World`: every decay that emits no proton is forced to contain a dark particle. Both ends of the window depend on the size of the hypothesised branching. The upper end 199/200 uses B ≥ 1/200, and the lower end 197/200 uses B < 3/200. The converse also holds and is proved below.

## How it follows from the hypothesis

1. **Every purely visible decay contains a proton.** Take a final state s with positive rate whose products are all visible. Baryon conservation (`baryon_cons`) says their baryon numbers add up to 1. So some product i has positive baryon number (`exists_pos_of_sum`). Masses are nonnegative, so mass i is at most the total mass of s (`le_sum_map`). Energy conservation says that total is below m_n. Then `light_baryon` forces i = proton.
2. **Every channel is either proton-bearing or dark, and never both.** Take any s with positive rate. If it contains the proton, it is not a `DarkDecay`. If it contains no proton, step 1 says it must contain a dark particle, so it is a `DarkDecay`. Channels with zero rate add nothing. So for every s, rate s = (proton indicator)(s) + (dark indicator)(s) (`split`).
3. **The two rates add up to the total.** Both indicator series are summable. Summing step 2 gives totalRate = protonRate + darkRate (`total_eq`).
4. **The total rate is positive.** It is a sum of nonnegative terms. If it were 0, the dark branching would be 0, which contradicts B ≥ 1/200 (`total_pos`). So the proton yield equals 1 − B (`yield_eq`).
5. **The bounds.** From 1/200 ≤ B < 3/200 we get 197/200 < 1 − B ≤ 199/200.

## Why the hypothesis is needed

In the sample world with b = 0, the only channel is p e ν̄. Every decay emits a proton, so the yield is exactly 1. That is above 199/200, so the Result fails (`needs`). Steps 1 to 3 hold in every World, so the proton yield always equals 1 − B. The hypothesised band for B is what puts the yield inside (197/200, 199/200]. `reverse` shows that this band for the proton yield implies the hypothesis.

```lean
/-- Fraction of neutron decays whose final state contains a proton. -/
def protonYield (w : World) : ℝ := w.protonRate / w.totalRate

/-- More than 98.5% and at most 99.5% of neutron decays emit a proton. -/
def Result (w : World) : Prop :=
  197 / 200 < protonYield w ∧ protonYield w ≤ 199 / 200
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** Result says 197/200 < protonYield ≤ 199/200. The English line says "between 98.5% and 99.5%." That is the same claim. The only difference is that the English doesn't say which ends are strict, and that's harmless.
- **From the wild part.** The Result is a restatement of the Hypothesis. The modelling assumptions do the real work: baryon conservation, `light_baryon`, energy conservation and nonnegative masses. They force every protonless channel to contain a dark particle. That gives protonYield = 1 − B in every World, with no help from the hypothesis. The Hypothesis then fixes 1/200 ≤ B < 3/200, and the Result is just that band rewritten as 1 − B. The writeup proves the converse itself (`reverse`), so Hypothesis and Result are equivalent. The wild claim is not being used to get anything new; it is being turned into its complement. The only other place the hypothesis is used is to show the total rate is positive, which is trivial.
- **Physics.** The "proton yield" is Br(n → p + anything). Fornal and Grinstein's whole setup rests on τ_beam = τ_n / Br(n → p + anything), with Br ≈ 99% (arXiv:1801.01124). This Result is that sentence, minus the lifetime ratio. It adds no new observable and no new constraint. It also says nothing about neutron stars or the constraints on specific channels, where the real tension is (arXiv:2306.11349; the Los Alamos n → χγ search, arXiv:1802.01595).
- **Novelty.** This is known: it is the premise of the original paper. Search: "Fornal Grinstein neutron dark decay branching ratio beam lifetime proton counting."
- **Verdict.** Don't keep it. It is a tautology dressed up as a prediction.

Sources:
- [Fornal & Grinstein, arXiv:1801.01124](https://arxiv.org/pdf/1801.01124.pdf)
- [OSTI: Dark Matter Interpretation of the Neutron Decay Anomaly](https://www.osti.gov/pages/biblio/1436537-dark-matter-interpretation-neutron-decay-anomaly)
- [arXiv:2306.11349](https://web3.arxiv.org/pdf/2306.11349)
- [Dark Side of the Neutron?, arXiv:1811.03086](https://arxiv.org/pdf/1811.03086)
- [Search for n → X + γ, arXiv:1802.01595](https://arxiv.org/pdf/1802.01595)
