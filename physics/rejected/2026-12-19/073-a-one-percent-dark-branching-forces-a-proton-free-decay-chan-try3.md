# A one percent dark branching forces a proton-free decay channel that emits both a dark particle lighter than the neutron and a fermion

- Hypothesis: #73 Neutrons decay into the dark ([file](../../hypotheses/073-neutrons-decay-into-the-dark.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [073-a-one-percent-dark-branching-forces-a-proton-free-decay-chan-try3.lean](073-a-one-percent-dark-branching-forces-a-proton-free-decay-chan-try3.lean)

## Result

In every World where about one percent of neutron decays are dark, the free neutron has at least one decay channel with all four of these properties:
- it occurs with nonzero rate;
- no proton comes out;
- one product is a dark-sector particle lighter than the neutron (939.565 MeV);
- one product is a fermion, meaning its twice-spin is odd.

So the dark decay cannot be purely bosonic. For example, "neutron goes to a dark scalar plus a photon" can never be the channel. Some spin-1/2 particle has to come out, and the dark sector has to contain a species lighter than the neutron.

## How it follows from the hypothesis

1. **The total rate is positive.** Ordinary beta decay has positive rate and is one term of a summable series with nonnegative terms. So the total (the bottle rate) is at least that term, and is positive.
2. **The dark rate is positive.** The hypothesis gives darkRate / totalRate ≥ 1/200 > 0. The denominator is positive, so the numerator must be too.
3. **Some channel is dark.** Suppose every term of the dark-indicator series were at most zero. Each term is also nonnegative, so every term would be zero and the dark rate would be 0. That contradicts step 2, so some term is positive. Any term outside the indicator set is 0, so the final state s for that term satisfies `DarkDecay` and has positive rate. This gives a dark product i and no proton.
4. **The dark product is lighter than the neutron.** All masses are nonnegative, so the mass of any member of s is at most the total mass of s. Energy conservation keeps that total below the neutron mass.
5. **The channel emits a fermion.** Spin conservation makes the total twice-spin of s odd. By induction on multisets, a sum of even numbers is even. If every product had even twice-spin, the total would be both odd and even, which `omega` rules out. So some product of s has odd twice-spin.

## Why the hypothesis is needed

Take the frozen sample world with dark branching 0. Its only possible decays are beta decay and the dark channel. The dark channel has rate 0, and beta decay contains a proton. So no proton-free channel occurs, and Result fails. The World axioms allow such dark-free worlds. Only the nonzero dark rate that the hypothesis demands forces a proton-free channel to exist. Spin and energy conservation then pin down what that channel must contain.

```lean
/-- Some neutron decay channel occurs with nonzero rate, emits no proton, contains a
dark particle lighter than the neutron, and contains a fermion (odd twice-spin). -/
def Result (w : World) : Prop :=
  ∃ s : Multiset (Fin w.n), 0 < w.rate s ∧ w.proton ∉ s ∧
    (∃ i ∈ s, w.dark i ∧ w.mass i < neutronMass) ∧
    (∃ j ∈ s, Odd (w.twoSpin j))
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**1. MATCH: mostly yes, with some overreach.** The "## Result" bullets match the Lean `Result` exactly: a channel with positive rate, no proton, a dark product lighter than the neutron, and a product with odd twice-spin. The prose then claims more than `Result` says:
- "So the dark decay cannot be purely bosonic … 'neutron goes to a dark scalar plus a photon' can never be the channel." `Result` only says that *some* channel has a dark particle and *some* fermion. It doesn't stop a bosonic channel from existing alongside it. That channel is in fact ruled out, but by the `spin_cons` axiom applied to every channel, not by `Result`.
- The fermion in `Result` can be any product, including a visible one such as an antineutrino. So "some spin-1/2 particle has to come out" of *the dark decay* is a little loose.
I wasn't sure, so the rule makes this NO.

**2. FROM_WILD: NO.** The hypothesis is used for one thing: darkBranching ≥ 1/200, which gives darkRate > 0. Any nonzero dark branching (say 10⁻⁹) gives the same `Result`, so the "about one percent" part, which is the wild claim, plays no role. Everything else comes from the World modelling axioms:
- The dark product being lighter than the neutron is just `energy_cons` plus `mass_nonneg`.
- The fermion is just `spin_cons`: the twice-spins sum to an odd number, so at least one is odd.
- "No proton" is built into the definition of `DarkDecay`.
So the theorem amounts to "a positive sum of nonnegative terms has a positive term, and that term obeys the conservation axioms." This is ordinary bookkeeping, not a consequence of neutron dark decay. The "Why the hypothesis is needed" section only shows that a *nonzero* dark rate is needed, which proves the point.

**3. NOVELTY: KNOWN.** I didn't run a web search for this. The novelty call rests on the papers the hypothesis entry itself cites, which I know but didn't re-read. Fornal & Grinstein (https://arxiv.org/abs/1801.01124) set up exactly these channels from the start: n → χγ and n → χφ, where χ is a dark *fermion* (forced by angular momentum conservation) with mass between 937.900 and 938.783 MeV, i.e. lighter than the neutron and stable against its own decay. That χ must be a fermion lighter than the neutron is the paper's opening kinematic constraint, not a new result. The follow-up review (https://arxiv.org/abs/2306.11349) repeats it.

**Verdict:** not worth keeping. The result is a known conservation-law constraint dressed up as a consequence of the 1% hypothesis, and the hypothesis is used only to make the dark rate nonzero.
