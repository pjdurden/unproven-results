# A Lee–Wick partner makes the propagator unbounded in every upper half-plane below height Γ/2

- Hypothesis: #72 Effects precede causes at LHC scale ([file](../../hypotheses/072-effects-precede-causes-at-lhc-scale.md), [Lean](../../formal/H072.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [072-a-lee-wick-partner-makes-the-propagator-unbounded-in-every-u-try2.lean](072-a-lee-wick-partner-makes-the-propagator-unbounded-in-every-u-try2.lean)

## Result
Assume a Lee–Wick world. Then every species has an extra pole of width Γ > 0 with the following property: for every height c < Γ/2, the energy-plane propagator is unbounded on the half-plane Im E > c.

Physically, a retarded response that is allowed to grow causally like e^{ct} must stay bounded on Im E > c. So the Lee–Wick propagator cannot be read as a causal response with any growth rate below Γ/2. The acausal "effects before causes" behaviour cannot be swapped for a slow causal runaway. The only causal reading would need a runaway growing at rate Γ/2 or faster.

## How it follows from the hypothesis
1. For species `i`, the hypothesis supplies a partner pole `q` with `0 < q.width`, `0 < q.pos.im`, and a genuine singularity `PoleAt (energyPropagator w i) q.pos`.
2. Because `0 < q.pos.im`, the modelling axiom `|q.pos.im| = q.width / 2` becomes `q.pos.im = q.width / 2`. This turns a bound on the width into the pole's height above the real axis.
3. Take any `c < q.width / 2` and any bound `B`. Apply `PoleAt` with radius `ε = q.pos.im - c > 0`. This gives a point `z` with `‖z - q.pos‖ < ε` and `B < ‖G(z)‖`.
4. From `|Im(z - q.pos)| ≤ ‖z - q.pos‖ < q.pos.im - c` we get `Im z > c`. So the large value of `G` is reached inside the half-plane `Im E > c`.

## Why the hypothesis is needed
Take an ordinary unstable partner with exactly the same mass, width and residue (mass 2, width 1, residue −1) but placed in the usual lower half-plane at `2 - i/2`. This world is otherwise identical.

On `Im E > 1/4` its propagator obeys `|1/(E-1)| ≤ 4` and `|1/(E-(2-i/2))| ≤ 4/3`, so it is bounded by 6. That contradicts the Result at `c = 1/4 < Γ/2`. So it is the upper half-plane placement, the acausal part of the claim, that makes the Result true. Mass, width, wrong sign and finiteness alone are not enough.

```lean
/-- For every species there is an unstable extra pole of width `Γ > 0` such that the
energy-plane propagator is unbounded on every half-plane `Im E > c` with `c < Γ/2`:
no causal reading with growth rate below `Γ/2` exists. -/
def Result (w : World) : Prop :=
  ∀ i : Fin w.n, ∃ q ∈ w.extraPoles i, 0 < q.width ∧
    ∀ c : ℝ, c < q.width / 2 → ∀ B : ℝ, ∃ z : ℂ, c < z.im ∧ B < ‖energyPropagator w i z‖
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The formal statement says: there is a pole q with width > 0, and for every c < q.width/2 and every bound B, some point z has Im z > c and |G(z)| > B. The English says the same thing. The extra physics gloss ("no causal reading with growth rate below Γ/2") is the standard Paley–Wiener/Laplace fact. It is commentary, not a stronger formal claim.
- **From the wild part: no, it's a restatement.** The hypothesis already says the propagator has a true singularity at q.pos, and that Im q.pos > 0. The modelling assumption |Im pos| = width/2 turns this into Im q.pos = Γ/2. The Result then only says that a function blowing up at a point of height Γ/2 is unbounded on any half-plane Im E > c with c < Γ/2. That is the definition of `PoleAt` plus |Im w| ≤ |w|. So the Result is "there is a pole in the upper half-plane," re-expressed through a family of half-planes. The wrong sign, the mass ordering and UV finiteness are never used. The "why the hypothesis is needed" counterexample only shows that the conclusion depends on the hypothesised pole position. That is exactly what happens when a result restates its hypothesis. The physical reading is simply what an upper-half-plane pole means.
- **Novelty: known.** Lee–Wick partners come as complex-conjugate pole pairs with the acausal pole at M² + iMΓ in the upper half-plane. Coleman's acausality argument and the later literature (Grinstein–O'Connell–Wise O(N); Donoghue–Menezes; Kubo–Kugo) cover this. Searching for a "growth rate Γ/2" phrasing found nothing specific, but the content is textbook: the acausal precursor goes like e^{Γt/2} for t < 0.
- **Verdict:** Not worth keeping. It's a near-tautological unpacking of the hypothesis.

Sources:
- [Causality as an emergent macroscopic phenomenon: Lee-Wick O(N) model (0805.2156)](https://arxiv.org/pdf/0805.2156)
- [Massive poles in Lee-Wick QFT (1812.03603)](https://arxiv.org/pdf/1812.03603)
- [Unitarity, Lorentz invariance and causality in Lee-Wick theories (0810.1928)](https://arxiv.org/pdf/0810.1928)
- [Causality, unitarity and stability in quantum gravity (2206.04072)](https://arxiv.org/pdf/2206.04072)
- [Kubo–Kugo 2023 (2308.09006)](https://web3.arxiv.org/pdf/2308.09006)
- [Ghost problems from Pauli-Villars to fourth-order gravity (2004.00376)](https://arxiv.org/pdf/2004.00376)
