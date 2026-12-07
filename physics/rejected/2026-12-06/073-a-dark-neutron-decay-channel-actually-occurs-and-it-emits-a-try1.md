# A dark neutron decay channel actually occurs, and it emits a neutral dark particle lighter than the neutron along with a fermion

- Hypothesis: #73 Neutrons decay into the dark ([file](../../hypotheses/073-neutrons-decay-into-the-dark.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [073-a-dark-neutron-decay-channel-actually-occurs-and-it-emits-a-try1.lean](073-a-dark-neutron-decay-channel-actually-occurs-and-it-emits-a-try1.lean)

## Result
In any world, `Result w` says the following. The free neutron has a decay channel with nonzero rate that contains no proton. That channel emits a dark particle that is electrically neutral and lighter than the neutron. The same final state also contains at least one particle with half-odd-integer spin, so a fermion is always among the decay products.

The ordinary rules (energy, charge, spin and baryon conservation) do not force any of this, because they allow every dark channel to have zero rate. The hypothesis is what forces it. Once the dark branching fraction is about one percent, a real proton-free channel must exist. Energy conservation then puts an upper bound on the dark particle's mass. Angular momentum conservation (the neutron is a fermion) then puts a fermion in that channel.

## How it follows from the hypothesis
1. `darkRate_ne_zero`: the hypothesis gives `darkBranching ≥ 1/200`. If `darkRate = 0`, then `darkBranching = 0 / totalRate = 0`, which is a contradiction.
2. `exists_dark_channel`: suppose every dark-decay final state had rate at most 0. Rates are nonnegative, so each of those rates would be exactly 0. The indicator-weighted function would then be identically zero, its sum `darkRate` would be 0, and step 1 rules that out. So some final state `s` is a dark decay (it has a dark product `i` and no proton) and has `0 < rate s`.
3. `mass_le_sum`: all masses are nonnegative, so any member of a multiset has mass at most the multiset's total mass. This is proved by multiset induction. Combined with `energy_cons` on `s`, it gives `mass i < neutronMass`.
4. `dark_neutral` gives `charge i = 0`.
5. `even_sum_of_all_even` and `exists_odd_of_odd_sum`: if every element of a multiset of naturals is even, the sum is even (by induction). So an odd sum must have an odd element. `spin_cons` says the total of `twoSpin` over `s` is odd, so some `j ∈ s` has odd `twoSpin j`, meaning half-odd-integer spin.

## Why the hypothesis is needed
Take the sample world with dark branching 0. Only two channels could have nonzero rate: beta decay and the dark channel. The beta channel contains a proton. The dark channel has rate `0 + 0 = 0`. So no channel with nonzero rate is proton-free, and `Result` fails. This world satisfies every conservation law, so those laws alone do not give the result.

```lean
/-- Some neutron decay channel with nonzero rate emits no proton, contains a neutral dark particle
lighter than the neutron, and contains a fermion (odd twice-spin). -/
def Result (w : World) : Prop :=
  ∃ s : Multiset (Fin w.n), 0 < w.rate s ∧ w.proton ∉ s ∧
    (∃ i ∈ s, w.dark i ∧ w.charge i = 0 ∧ w.mass i < neutronMass) ∧
    (∃ j ∈ s, Odd (w.twoSpin j))
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English says the channel emits a neutral dark particle "along with a fermion", which suggests a second particle. `Result` only asks for some `j ∈ s` with odd `twoSpin j`, and `j` can be the dark particle `i` itself. In the paper's own channel, n → χγ, the only fermion is χ, so "along with" claims more than `Result` does. The English also calls this a "dark decay channel". `Result` gives that a looser meaning: a proton-free channel that contains some dark species.
- **FROM_WILD:** The hypothesis is only used to get `darkRate ≠ 0`. The ~1% figure does no work, since any nonzero dark branching gives the same result. The rest is built into the model:
  - `energy_cons` gives the mass bound, together with nonnegative masses.
  - `dark_neutral` gives neutrality, which is simply assumed for all dark species.
  - `spin_cons` gives the fermion: an odd sum has an odd term.
  
  So `Result` amounts to "a dark channel has nonzero rate" plus some modelling axioms. That is a restatement of the qualitative hypothesis, not a consequence of its wild part, the 1% fraction. The "lighter than the neutron" bound is also weak. The real constraint is m_χ > 937.900 MeV from ⁹Be stability, and the model doesn't capture it.
- **NOVELTY:** Fornal and Grinstein state outright that n → χ + γ (or χ + φ) needs a neutral dark fermion with 937.900 < m_χ < 939.565 MeV. Their bound is stronger than this result. Later papers repeat the same window.
- **Searches:** "Fornal Grinstein neutron dark decay dark fermion mass range 937.900 939.565 MeV".
- **Sources:** [arXiv:1801.01124](https://arxiv.org/abs/1801.01124), [arXiv:1811.03086](https://arxiv.org/pdf/1811.03086), [arXiv:1806.00903](https://arxiv.org/pdf/1806.00903), [arXiv:1803.01334](https://arxiv.org/pdf/1803.01334)
- **Verdict:** Not worth keeping.
