# A Lee-Wick propagator cannot be written as any sum of ordinary (causal) resonances

- Hypothesis: #72 Effects precede causes at LHC scale ([file](../../hypotheses/072-effects-precede-causes-at-lhc-scale.md), [Lean](../../formal/H072.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [072-a-lee-wick-propagator-cannot-be-written-as-any-sum-of-ordina-try2.lean](072-a-lee-wick-propagator-cannot-be-written-as-any-sum-of-ordina-try2.lean)

## Result
For every particle species in a Lee-Wick world, no finite list of resonances fits the propagator. This holds even when the residues are arbitrary complex numbers and every pole lies in the closed lower half energy plane (ordinary decaying resonances at `M - iΓ/2`, or stable poles on the real axis). Such a sum never matches the energy-plane propagator, even if it only has to match on the upper half-plane `Im E > 0`.

In physical terms, no reshuffling of ordinary positive-time resonances, with any couplings and any number of them, can reproduce the Lee-Wick amplitude. The acausal part cannot be absorbed into a redefinition of causal states.

## How it follows from the hypothesis
1. **Uniform bound for causal sums.** Take a resonance sum `Σ c_k/(E - z_k)` with every `Im z_k ≤ 0`. Suppose `Im E ≥ h > 0`. Then `|E - z_k| ≥ Im(E - z_k) = Im E - Im z_k ≥ h`. So each term has norm at most `|c_k|/h`. By the triangle inequality (induction on the list), the whole sum has norm at most `(Σ|c_k|)/h`. This bound does not depend on `E`, so the sum is bounded on the band `Im E ≥ h`.
2. **The Lee-Wick partner lies strictly inside the upper half-plane.** The hypothesis gives, for each species, a partner pole `q` with `Im q.pos > 0`, and the energy propagator really is singular there (`PoleAt`). Set `h = Im q.pos / 2 > 0`.
3. **The singularity reaches into the band.** Apply `PoleAt` with radius `ε = h` and bound `B = (Σ|c_k|)/h`. This gives a point `z` with `|z - q.pos| < h` and `|D(z)| > B`. Since `|Im(z - q.pos)| ≤ |z - q.pos| < h`, we get `Im z > Im q.pos - h = h`. So `z` lies in the band `Im z ≥ h`, and in particular in the upper half-plane.
4. **Contradiction.** If the resonance sum matched `D` on the upper half-plane, then at `z` we would have `B < |D(z)| = |sum(z)| ≤ B` by step 1. That is impossible, so no causal expansion exists.

## Why the hypothesis is needed
The argument depends entirely on the wild part of the claim: the partner pole sits at `M + iΓ/2` (upper half-plane), and the propagator is genuinely singular there. Without it, the result can fail.

In the ordinary world `plainWorld` (one species, light pole of mass 1, no partner), the propagator is `1/(E - 1)`. That is exactly the one-term causal resonance sum with residue 1 at `z = 1`, where `Im z = 0 ≤ 0`. So `Result` fails there (`needs`).

The same thing happens for any world whose extra poles all sit at `M - iΓ/2`: it has the obvious causal expansion. UV finiteness and the wrong-sign residue are never used in the proof. Only the upper-half-plane singularity matters, and that is the "effects before causes" content.

```lean
/-- A resonance term: complex residue `c` at energy-plane position `z`. -/
structure Resonance : Type where
  c : ℂ
  z : ℂ

/-- The sum of resonance terms `Σ c_k / (E - z_k)`. -/
def resonanceSum (L : List Resonance) (E : ℂ) : ℂ :=
  (L.map (fun r => r.c / (E - r.z))).sum

/-- A causal resonance expansion of species `i`: all resonances lie in the closed lower
half-plane, and the sum reproduces the energy propagator on the upper half-plane. -/
def CausalExpansion (w : World) (i : Fin w.n) (L : List Resonance) : Prop :=
  (∀ r ∈ L, r.z.im ≤ 0) ∧
    ∀ E : ℂ, 0 < E.im → energyPropagator w i E = resonanceSum L E

/-- No species admits any causal resonance expansion, whatever the residues. -/
def Result (w : World) : Prop :=
  ∀ i : Fin w.n, ∀ L : List Resonance, ¬ CausalExpansion w i L
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH.** `Result` says that for every species `i` and every list `L`, `¬CausalExpansion w i L`. That means no finite sum of `c_k/(E − z_k)`, with complex `c_k` and all `Im z_k ≤ 0`, equals `energyPropagator` on `Im E > 0`. The English says the same thing. The "physical terms" paragraph ("no reshuffling of causal states…") goes a little further than the formal statement, but only as interpretation, and the technical claim is stated accurately.

**FROM_WILD is NO.** The result is a restatement of the hypothesis. The model's own docstring defines causality as "analytic in Im E > 0". The hypothesis then assumes directly that the full propagator is singular (`PoleAt`) at a point with `Im pos > 0`. `Result` only says that this function is not equal on the upper half-plane to a finite sum of lower-half-plane poles. That is the elementary fact that such a sum is bounded on a band `Im E ≥ h > 0`, so it cannot match a function that blows up inside that band. In other words, "singular in the UHP" implies "not analytic in the UHP" implies "not causal", which is the acausality conjunct rewritten.

The proof's own "why needed" section admits that the wrong-sign residue, the heavy mass, UV finiteness and `PairUVFinite` are never used. So the parts of the hypothesis that carry physics (the finiteness that is supposed to solve the hierarchy problem, and the ghost norm) do no work. Only the assumed UHP pole matters, and the conclusion is that assumption plus one triangle inequality. Nothing about Lee–Wick physics is derived. A further point against it: the model just declares the pole to be in the UHP. In real Lee–Wick theory the pole location and the contour prescription (Cutkosky–Landshoff–Olive–Polkinghorne, and fakeons) are the subtle part, and the toy model skips that entirely. Not worth keeping.

**NOVELTY is KNOWN.** The Lee–Wick literature treats it as standard that complex-conjugate pole pairs, with one pole in the "wrong" half-plane, break the analyticity needed for retarded/causal response. It is the defining source of microscopic acausality in Grinstein–O'Connell–Wise, and Grinstein–O'Connell–Wise's Lee–Wick O(N) paper (0805.2156) points out that the pole M² + iMΓ has positive imaginary part. The 2022 causality review (2206.04072) states that complex-conjugate poles entail a violation of causality. The rest is textbook complex analysis: the Titchmarsh theorem, and the fact that a function analytic in the UHP cannot have a pole there.

Search run: "Lee-Wick propagator complex conjugate poles upper half plane acausal not analytic retarded".

Sources:
- [Causality as an emergent macroscopic phenomenon: the Lee-Wick O(N) model (0805.2156)](https://arxiv.org/pdf/0805.2156)
- [Unitarity, Lorentz invariance and causality in Lee-Wick theories (0810.1928)](https://arxiv.org/pdf/0810.1928)
- [Causality, unitarity and stability in quantum gravity (2206.04072)](https://arxiv.org/pdf/2206.04072)
- [Massive poles in Lee-Wick quantum field theory (1812.03603)](https://arxiv.org/abs/1812.03603v2)
- [Ghost problems from Pauli-Villars to fourth-order gravity (2004.00376)](https://arxiv.org/pdf/2004.00376)
- [Fakeons, microcausality and the classical limit of quantum gravity (1809.05037)](https://arxiv.org/pdf/1809.05037)
- [Kubo–Kugo (2308.09006)](https://web3.arxiv.org/pdf/2308.09006)
