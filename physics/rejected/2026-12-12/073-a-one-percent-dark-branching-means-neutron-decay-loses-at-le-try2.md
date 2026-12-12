# A one-percent dark branching means neutron decay loses at least half a percent of visible baryon number

- Hypothesis: #73 Neutrons decay into the dark ([file](../../hypotheses/073-neutrons-decay-into-the-dark.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [073-a-one-percent-dark-branching-means-neutron-decay-loses-at-le-try2.lean](073-a-one-percent-dark-branching-means-neutron-decay-loses-at-le-try2.lean)

## Result
Take any free-neutron world with about one percent dark branching. Weight each decay channel by its rate and sum, over any collection of channels, the baryon number carried by the visible (Standard Model) products. That total is never more than 199/200 of the neutron's total decay rate. The neutron carries one unit of baryon number. So on average at least 0.5% of a unit leaves the visible world in every neutron decay.

This holds even when the dark sector does unusual things. Dark channels may also emit visible antibaryons, and some channels may contain both a proton and dark particles. Neither case can push the visible baryon yield back up. Only the lower half of the hypothesis is used: a branching of at least 1/200.

## How it follows from the hypothesis
1. **`mem_light`**: in any channel with nonzero rate, every product is lighter than the neutron. Masses are nonnegative, so each one is at most the total, and the total is below the neutron mass by energy conservation.
2. **`vis_pos`**: so any visible product with positive baryon number is the proton (`light_baryon`).
3. **`one_proton`**: no allowed channel contains two protons, because 2 × 938.272 MeV is more than 939.565 MeV.
4. **`vb_nonpos`, `vb_le_one`**: so the visible baryon number of an allowed channel is at most 0 when it has no proton and at most 1 when it has one.
5. **`term_le`**: for every channel, rate × visible baryon number ≤ the rate counted only if the channel has a proton. Summed over any finite set of channels, this is at most `protonRate`.
6. **`split_le`, `proton_dark_le`**: proton channels and dark decays never overlap, because a dark decay has no proton. So `protonRate + darkRate ≤ totalRate`.
7. **`total_pos`, `main`**: beta decay makes the total rate positive. The hypothesis then gives `darkRate ≥ totalRate/200`. Chaining steps 5 and 6 gives the bound 199/200 · `totalRate`.

## Why the hypothesis is needed
In a world with no dark decays (`sample 0`), beta decay carries all the rate and has visible baryon number 1. That single channel already gives 1 > 199/200, so the Result fails (`needs`). Across the whole sample family with dark branching b, the best visible baryon yield is 1 − b. So the Result holds there exactly when b ≥ 1/200. A smaller but nonzero dark branching, such as 0.4%, is not enough. The quantitative size of the claim is what makes the bound true.

```lean
open Classical in
-- Visible baryon number of a final state: baryon number carried by its non-dark products.
def World.visBaryon (w : World) (s : Multiset (Fin w.n)) : ℝ :=
  (s.map (fun j => if w.dark j then (0 : ℝ) else (w.baryon j : ℝ))).sum

/-- Over any collection of decay channels, the rate-weighted visible baryon number
produced is at most 199/200 of the neutron's total decay rate. -/
def Result (w : World) : Prop :=
  ∀ F : Finset (Multiset (Fin w.n)),
    ∑ s ∈ F, w.rate s * w.visBaryon s ≤ (199 / 200) * w.totalRate
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The formal Result is narrower than the English. In Lean, for every finite set of channels, the sum of rate × visible baryon number is at most (199/200)·totalRate. The English adds things Lean does not say:
  - "Leaves the visible world" and "neutron decay loses visible baryon number" imply a conservation story. In the model, dark particles carry real baryon numbers (`baryon_cons` only applies to purely visible states), and `visBaryon` just reads them as zero.
  - "At least 0.5% of a unit … in every neutron decay" turns a bound on a rate-weighted sum into a statement about each decay.
  - The headline says "≥1% dark branching", but the theorem needs only a branching ≥ 1/200.
  - Overall the English oversells what Lean proves. In my reading, that rules out MATCH.
- **FROM_WILD.** The proof is bookkeeping built into the model's definitions:
  - `DarkDecay` is defined as "contains a dark particle and no proton".
  - A small mass gap (2·m_p > m_n) plus `light_baryon` stops any allowed channel from having a visible baryon yield above 1[proton ∈ s].
  - So visible yield ≤ protonRate ≤ totalRate − darkRate, and the hypothesis enters only as darkRate ≥ totalRate/200.
  - The physics content is just "proton-channel fraction ≤ 1 − dark branching". That is the defining premise of Fornal–Grinstein: they explain the beam (proton-counting) vs. bottle lifetime gap with Br(n→p+X) ≈ 99%. The baryon-number wording is a relabelling of protonRate/totalRate ≤ 199/200, which is a restatement of the hypothesis, not a consequence of it. The "needs" check (sample 0 fails) only shows the hypothesis is used numerically, not that the use is non-trivial.
- **NOVELTY.** This is known. Fornal and Grinstein (arXiv:1801.01124) already state that beam experiments measure τ_n / Br(n→p+anything), with Br ≈ 99% under the dark-decay hypothesis. They also give χ baryon number 1, which is the "visible baryon deficit" in other words. Follow-up reviews say the same thing.
- **Verdict:** not worth keeping. It is a tautological restatement of the hypothesis, and the English overclaims relative to the Lean statement.
- **Searches:** one standard web search: "Fornal Grinstein neutron dark decay branching fraction 1% beam bottle lifetime proton rate baryon number dark sector".
- **Sources:**
  - [arXiv:1801.01124](https://arxiv.org/pdf/1801.01124.pdf)
  - [Dark Side of the Neutron? (arXiv:1811.03086)](https://arxiv.org/pdf/1811.03086)
  - [Neutron's Dark Secret review (arXiv:2007.13931)](https://ar5iv.arxiv.org/html/2007.13931)
  - [arXiv:2306.11349](https://web3.arxiv.org/pdf/2306.11349)
  - [ar5iv 1810.00862](https://ar5iv.labs.arxiv.org/html/1810.00862)
