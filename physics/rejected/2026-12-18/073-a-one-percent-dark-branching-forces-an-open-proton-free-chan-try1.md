# A one percent dark branching forces an open proton-free channel containing a dark particle lighter than the neutron

- Hypothesis: #73 Neutrons decay into the dark ([file](../../hypotheses/073-neutrons-decay-into-the-dark.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [073-a-one-percent-dark-branching-forces-an-open-proton-free-chan-try1.lean](073-a-one-percent-dark-branching-forces-an-open-proton-free-chan-try1.lean)

## Result
In any world where the hypothesis holds, the free neutron has a decay channel with these properties:
- its rate is strictly positive;
- it emits no proton;
- it contains a dark-sector species whose mass is strictly below the neutron mass, 939.565 MeV.

So the dark sector cannot consist only of heavy states. At least one dark particle must be kinematically accessible below the neutron mass, and it must be produced in a channel that is invisible to proton counting.

## How it follows from the hypothesis
1. The hypothesis gives `1/200 ≤ darkRate / totalRate`. If `darkRate = 0`, the quotient would be `0`, which contradicts this bound. So `darkRate ≠ 0` (`darkRate_ne_zero`).
2. `darkRate` is a `tsum` of indicator values. If every term were zero, the sum would be zero by `tsum_congr` and `tsum_zero`. So some final state `s` has a nonzero indicator term (`exists_dark_channel`).
3. A nonzero indicator term forces `s` to lie in the dark-decay set. Otherwise the term is `0` by `Set.indicator_apply_eq_zero`. Inside the set the term equals `rate s`, so `rate s ≠ 0`. Combined with `rate_nonneg`, this gives `0 < rate s`.
4. `DarkDecay s` supplies a dark species `i ∈ s` and the fact that the proton is not in `s`.
5. Write `s = i ::ₘ t`. All masses are nonnegative, so `mass i ≤ (s.map mass).sum` (`mass_le_sum`). Energy conservation for the open channel gives `(s.map mass).sum < neutronMass`. Therefore `mass i < neutronMass`.

## Why the hypothesis is needed
In the sample world with dark branching `0`, only the beta channel `{p, e, ν̄}` has positive rate, and that channel contains a proton. The dark channel `{χ, γ}` exists as a final state but has rate zero. So no positive-rate, proton-free channel with a dark particle exists, and Result fails. Every other axiom of `World` holds in that world.

```lean
/-- Some open (positive rate) decay channel of the free neutron emits no proton and
contains a dark-sector species strictly lighter than the neutron. -/
def Result (w : World) : Prop :=
  ∃ s : Multiset (Fin w.n), 0 < w.rate s ∧ w.proton ∉ s ∧
    ∃ i ∈ s, w.dark i ∧ w.mass i < neutronMass
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English section headed "Result" says the same thing as the Lean `Result`: there is a decay channel with positive rate, no proton in it, and a dark species in it lighter than the neutron (939.565 MeV). The added sentences ("the dark sector cannot consist only of heavy states", "invisible to proton counting") just restate that in words and claim nothing extra.
- **From wild: no.** The proof only uses `darkRate ≠ 0`. The "about one percent" figure (1/200 ≤ branching < 3/200) plays no role: any nonzero dark branching gives the same result. Once you have a nonzero dark rate, the rest is bookkeeping: a nonzero sum has a nonzero term, the term lies in the dark-decay set, so that channel has positive rate. The mass bound then comes straight from the modelling axiom `energy_cons` plus `mass_nonneg`. So the result is "if dark decays happen at all, some dark decay is kinematically allowed." That is an unpacking of definitions and axioms, not a consequence of the wild claim. The "why the hypothesis is needed" check (branching 0) only shows that *some* dark rate is required, not that one percent is.
- **Novelty: known.** The kinematic point is in the source paper, and in sharper form. Fornal–Grinstein require the dark final state to weigh more than m_n − 1.664 MeV, so that ⁹Be stays stable, and less than m_n. For χ+γ that gives 937.900 < m_χ < 939.565 MeV, and later work narrows the upper edge to about 938.7–938.8 MeV. The Lean result gives only the trivial upper bound m < m_n.
- **Verdict.** Not worth keeping. It is a trivial, already-published consequence of energy conservation that never uses the hypothesis's actual 1% content.

Sources:
- [Fornal & Grinstein, arXiv:1801.01124](https://arxiv.org/pdf/1801.01124.pdf)
- [arXiv:1811.03086 "Dark Side of the Neutron?"](https://arxiv.org/pdf/1811.03086)
- [arXiv:1803.04961](https://arxiv.org/pdf/1803.04961v3)
- [Physics World coverage](https://physicsworld.com/a/neutron-anomaly-might-point-to-dark-matter/)
- [arXiv:2206.11262](https://arxiv.org/pdf/2206.11262)
