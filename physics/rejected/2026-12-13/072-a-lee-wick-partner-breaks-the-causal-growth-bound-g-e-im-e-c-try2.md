# A Lee–Wick partner breaks the causal growth bound ‖G(E)‖·Im E ≤ C above the light threshold

- Hypothesis: #72 Effects precede causes at LHC scale ([file](../../hypotheses/072-effects-precede-causes-at-lhc-scale.md), [Lean](../../formal/H072.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [072-a-lee-wick-partner-breaks-the-causal-growth-bound-g-e-im-e-c-try2.lean](072-a-lee-wick-partner-breaks-the-causal-growth-bound-g-e-im-e-c-try2.lean)

## Result
For every species, the energy-plane response G(E) cannot satisfy any bound of the form ‖G(E)‖ · Im E ≤ C on the upper half-plane. Such a bound holds for ordinary retarded responses built from real or lower-half-plane poles. Here the bound fails for every constant C, and the failure happens at energies whose real part is above the light pole's mass m.

Formally: for every species i and every real C, there is a complex energy E with Im E > 0 and Re E > mᵢ such that C < ‖G_i(E)‖ · Im E.

## How it follows from the hypothesis
1. The hypothesis gives a partner pole q for species i with mass M > m, Im pos > 0 and Re pos = M (from the modelling axiom). It also gives `PoleAt (energyPropagator w i) q.pos`, which says the full response is unbounded in every neighbourhood of that upper-half-plane point.
2. Pick a radius ε > 0 with ε ≤ (Im pos)/2 and ε ≤ (M − m)/2.
3. Apply `PoleAt` with height B = 2|C| / Im pos and radius ε. This gives a point z with ‖z − pos‖ < ε and ‖G(z)‖ > B.
4. The real and imaginary parts of z − pos are each at most ‖z − pos‖ < ε in size. So Im z > Im pos − ε ≥ (Im pos)/2 > 0, and Re z > M − ε ≥ (M + m)/2 > m.
5. Multiply the inequalities: ‖G(z)‖ · Im z ≥ ‖G(z)‖ · (Im pos)/2 > B · (Im pos)/2 = |C| ≥ C.

## Why the hypothesis is needed
In the ordinary world with no partner, G(E) = 1/(E − 1). For Im E > 0 we have Im E = Im(E − 1) ≤ ‖E − 1‖, so ‖G(E)‖ · Im E ≤ 1 everywhere on the upper half-plane. The result therefore fails with C = 1. The step that breaks the bound is the acausal part of the claim: a genuine singularity strictly inside the upper half-plane. The UV-finiteness and residue-sign parts of the hypothesis are not used.

```lean
/-- No causal growth bound: for every constant `C` the upper-half-plane response exceeds
`C / Im E` somewhere, at an energy above the light pole's mass. -/
def Result (w : World) : Prop :=
  ∀ i : Fin w.n, ∀ C : ℝ, ∃ E : ℂ,
    0 < E.im ∧ w.lightMass i < E.re ∧ C < ‖energyPropagator w i E‖ * E.im
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim says what `Result` says: for every species i and every real C, there is an E with Im E > 0 and Re E > mᵢ such that C < ‖G_i(E)‖·Im E. The English also says that ordinary responses obey the bound. `Result` does not formalise that, but the "Why the hypothesis is needed" section argues it correctly (the 1/(E−1) bound with C = 1). It is commentary, not an extra claim. I found no overclaim in the result statement itself.
- **FROM_WILD.** `Result` is essentially a restatement of one conjunct of `Hypothesis`. `PoleAt (energyPropagator w i) q.pos` with `0 < q.pos.im` already says G is unbounded in every neighbourhood of a point strictly inside the upper half-plane. Near that point Im E stays above Im(pos)/2 > 0, so "unbounded" turns into "‖G‖·Im E is unbounded" with a single ε-argument. The condition Re E > m comes only from `q.mass > lightMass` plus the modelling axiom `pos.re = mass`, by staying within ε of the pole. The proof uses no physics: residue sign, UV finiteness and `PairUVFinite` are all unused, as the authors themselves admit. "A function with a singularity in the upper half-plane is not a bounded-growth retarded/Herglotz-type response there" is textbook Titchmarsh/Kramers–Kronig material. The hypothesis does the work only because the result *is* the hypothesis, reworded as a growth bound. It is a trivial corollary, not a consequence of anything deeper.
- **NOVELTY.** Lee–Wick partners sitting at complex-conjugate pole pairs, with the upper-half-plane pole causing microscopic acausality, is the standard content of Lee–Wick, Coleman, and Grinstein–O'Connell–Wise (arXiv:0704.1845 and 0805.2156). Kubo–Kugo describe Coleman's causality-violation point, and Donoghue–Menezes discuss the complex pole at M² + iMΓ in the upper half-plane. Restating this as "‖G‖·Im E is unbounded" adds nothing new.
- **Verdict:** not worth keeping. It is a tautological repackaging of the acausal-pole assumption.

Sources:
- [Grinstein–O'Connell–Wise, arXiv:0704.1845](https://arxiv.org/abs/0704.1845)
- [Causality as an emergent macroscopic phenomenon: Lee-Wick O(N) model (arXiv:0805.2156)](https://arxiv.org/pdf/0805.2156)
- [Kubo–Kugo (arXiv:2308.09006)](https://web3.arxiv.org/pdf/2308.09006)
- [Donoghue–Menezes, Massive poles in Lee-Wick QFT (arXiv:1812.03603)](https://arxiv.org/pdf/1812.03603)
- [Ghost Problems from Pauli-Villars to Fourth-Order Quantum Gravity (arXiv:2004.00376)](https://arxiv.org/pdf/2004.00376)
