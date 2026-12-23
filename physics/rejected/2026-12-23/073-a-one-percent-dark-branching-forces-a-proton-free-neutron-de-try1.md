# A one percent dark branching forces a proton-free neutron decay mode with a light neutral dark particle and a fermion

- Hypothesis: #73 Neutrons decay into the dark ([file](../../hypotheses/073-neutrons-decay-into-the-dark.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [073-a-one-percent-dark-branching-forces-a-proton-free-neutron-de-try1.lean](073-a-one-percent-dark-branching-forces-a-proton-free-neutron-de-try1.lean)

## Result
If about one percent of free neutron decays are dark, then the neutron has a decay channel with nonzero rate that has these four properties:
- No proton is emitted.
- The channel contains a dark particle that is electrically neutral.
- That dark particle is lighter than the neutron (below 939.565 MeV).
- The channel also contains a particle with half-odd-integer spin, which may be the dark particle or a visible fermion.

None of this holds in a world where the dark branching is zero. There, every decay that actually happens emits a proton.

## How it follows from the hypothesis
1. **A dark channel must have positive rate.** Suppose no dark decay channel has positive rate. Rates are nonnegative, so the indicator-weighted summand defining `darkRate` is zero for every final state, and `darkRate = 0`. Then `darkBranching = 0 / totalRate = 0`, which contradicts the hypothesis's lower bound of 1/200. So some final state `s` is a dark decay with `0 < rate s`.
2. **No proton.** By the definition of a dark decay, `s` contains no proton.
3. **Neutral dark particle.** By the definition of a dark decay, `s` contains a dark species `i`. Dark species are electrically neutral, so `charge i = 0`.
4. **Lighter than the neutron.** Write `s = i ::ₘ t`. Energy conservation gives `mass i + Σ_t mass < neutronMass`. All masses are nonnegative, so `Σ_t mass ≥ 0` and therefore `mass i < neutronMass`.
5. **A fermion in the final state.** By induction on the multiset, if every member of `s` had even `twoSpin`, the total `twoSpin` would be even. Spin conservation says the total is odd, so some member `j ∈ s` has odd `twoSpin`.

## Why the hypothesis is needed
Take the sample world with dark branching 0:
- The only channels with positive rate are beta decay and the dark channel {dark fermion, photon}.
- The dark channel has rate 0 in this world.
- Beta decay contains a proton.

So no positive-rate channel is proton-free, and the Result fails. The hypothesis supplies the one missing ingredient: positivity of the dark rate.

```lean
/-- The neutron has a nonzero-rate decay mode emitting no proton, containing a neutral
dark particle lighter than the neutron, and containing a half-odd-integer-spin particle. -/
def Result (w : World) : Prop :=
  ∃ s : Multiset (Fin w.n), 0 < w.rate s ∧ w.proton ∉ s ∧
    (∃ i ∈ s, w.dark i ∧ w.charge i = 0 ∧ w.mass i < neutronMass) ∧
    (∃ j ∈ s, Odd (w.twoSpin j))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English headline lists the same four things Result requires: a channel with nonzero rate, no proton, a neutral dark species lighter than the neutron, and a particle with odd twoSpin. The side remark that none of this holds at zero dark branching is consistent. Any channel that satisfies Result is a DarkDecay with positive rate, so darkRate > 0 and darkBranching ≠ 0. One phrase goes slightly further than Result: "every decay that actually happens emits a proton" is stated as a general fact but is only shown for the sample world. It sits in commentary, not in the claim, so I do not count it as a mismatch.
- **FROM_WILD:** The proof uses only darkBranching > 0, meaning some dark channel has positive rate. The "one percent" figure plays no role. Any nonzero lower bound would give the same proof, so the wild part of the hypothesis is decorative.
  - Everything else comes straight from the modelling axioms:
    - DarkDecay's definition gives "no proton".
    - `dark_neutral` gives "neutral".
    - `energy_cons` with `mass_nonneg` gives "lighter than the neutron".
    - `spin_cons` with parity of the sum gives "a fermion is present".
  - So the content is "a positive dark rate means a dark channel exists", plus definitions unpacked by bookkeeping. Nothing here goes beyond what was built into the World structure.
- **NOVELTY:** This is the standard setup of Fornal and Grinstein's paper. Their dark channels n→χγ and n→χ e⁺e⁻ have a neutral dark fermion χ, and the final-state mass M_f must satisfy m_p − m_e < M_f < m_n. Result is a weaker version of that well-known kinematic condition. The ⁹Be stability bound in the companion paper is stricter than Result, and Result does not capture it.
  - Searched: "Fornal Grinstein neutron dark decay n → χ γ dark particle mass below neutron mass".
- **Verdict:** Not worth keeping. It is trivial given the axioms, and the "1%" adds nothing.

Sources:
- [Fornal & Grinstein, arXiv:1801.01124](https://arxiv.org/abs/1801.01124) ([ar5iv](https://ar5iv.arxiv.org/html/1801.01124))
- [Neutron Dark Decay review, arXiv:2306.11349](https://arxiv.org/pdf/2306.11349)
- [Testing dark decays of baryons in neutron stars, arXiv:1802.08282](https://arxiv.org/pdf/1802.08282)
