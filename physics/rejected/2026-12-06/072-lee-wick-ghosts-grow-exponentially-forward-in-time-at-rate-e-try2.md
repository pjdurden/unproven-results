# Lee–Wick ghosts grow exponentially forward in time, at rate exactly half their width

- Hypothesis: #72 Effects precede causes at LHC scale ([file](../../hypotheses/072-effects-precede-causes-at-lhc-scale.md), [Lean](../../formal/H072.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [072-lee-wick-ghosts-grow-exponentially-forward-in-time-at-rate-e-try2.lean](072-lee-wick-ghosts-grow-exponentially-forward-in-time-at-rate-e-try2.lean)

## Result
Every species has a negative-norm partner pole whose time-domain mode e^{-iE₀t} has modulus exactly e^{Γt/2}. On t ≤ 0 this modulus never exceeds 1, and for t > 0 it grows without bound. So a bounded Green's function built from the partner has to be supported on t < 0, which means it is advanced. The precursor reaches back in time with e-folding time exactly 2/Γ, a scale set entirely by the partner's width. For an ordinary resonance at M − iΓ/2 the same mode decays forward in time, and the Result fails.

## How it follows from the hypothesis
1. `amp_eq`: for any pole, ‖exp(−i·pos·t)‖ = exp(Re(−i·pos·t)) = exp(Im(pos)·t).
2. The hypothesis gives a partner q with negative residue, positive width and Im(pos) > 0. The modelling axiom |Im pos| = Γ/2 together with Im pos > 0 forces Im pos = +Γ/2. The upper half-plane is what fixes the sign.
3. Steps 1 and 2 give the growth law: amp(t) = exp(Γt/2) for every real t.
4. For t ≤ 0, Γt/2 ≤ 0, so the amplitude is at most 1 (the advanced branch stays bounded).
5. For any B, take t = 2(|B|+1)/Γ > 0. Then Γt/2 = |B|+1, and exp(|B|+1) ≥ |B|+2 > B (the retarded branch is unbounded).

## Why the hypothesis is needed
Take a world with one partner of the same mass, width and negative residue, but placed at the ordinary causal position 2 − i/2. Its mode has modulus exp(−t/2), so at t = −1 the amplitude is e^{1/2} > 1, and the bound on the past fails. Every non-sign ingredient (negative norm, positive width, mass) is present, so the Result fails only because the pole is in the lower half-plane. The Lee–Wick placement in the upper half-plane is exactly what makes it true.

```lean
/-- Modulus of the time-domain mode `e^{-i E₀ t}` of a pole at `E₀ = q.pos`. -/
def amp (q : Pole) (t : ℝ) : ℝ := ‖Complex.exp (-Complex.I * q.pos * (t : ℂ))‖

/-- Every species has a negative-norm, unstable pole whose mode grows exactly like
`e^{Γ t / 2}`: bounded by `1` in the past, unbounded in the future. -/
def Result (w : World) : Prop :=
  ∀ i : Fin w.n, ∃ q ∈ w.extraPoles i, q.residue < 0 ∧ 0 < q.width ∧
    (∀ t : ℝ, amp q t = Real.exp (q.width * t / 2)) ∧
    (∀ t : ℝ, t ≤ 0 → amp q t ≤ 1) ∧
    (∀ B : ℝ, ∃ t : ℝ, 0 < t ∧ B < amp q t)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The headline matches Result: negative residue, positive width, amp = e^{Γt/2}, amp ≤ 1 for t ≤ 0, unbounded for t > 0. The English then claims more than Result says, and none of these extras is formalized:
  - "a bounded Green's function built from the partner has to be supported on t < 0, which means it is advanced." Result defines no Green's function, no support condition and no advanced/retarded notion.
  - "the precursor reaches back in time with e-folding time exactly 2/Γ." This is physical interpretation, not part of the theorem.
  - "for an ordinary resonance the Result fails." This is a remark about a counterexample, not part of the theorem.
- **FROM_WILD.** Result is a restatement of one hypothesis conjunct passed through a textbook identity, not a consequence of the wild physics.
  - The math is |exp(−iE₀t)| = exp(Im E₀ · t). The modelling axiom |Im pos| = Γ/2 plus the assumed 0 < Im pos gives Im pos = Γ/2, and the rest is the monotonicity of exp.
  - The "wild" content, the upper-half-plane placement, is assumed directly as `0 < q.pos.im`. Result just rewrites it as growth of a mode.
  - The proof uses only three conjuncts, `residue < 0`, `0 < width` and `0 < pos.im`, and residue < 0 is simply passed through to the conclusion. `PoleAt`, `PairUVFinite`, `UVFinite`, and mass > lightMass are decorative.
  - The "why needed" counterexample (a pole at 2 − i/2) only shows that the sign of Im pos matters. That is tautological, because it is the hypothesis itself.
- **NOVELTY.** In the Lee–Wick literature it is standard that the wrong-sign-width pole gives an exponentially growing / early-decay mode, with acausality on a timescale set by the inverse width (Coleman; Lee–Wick; Grinstein–O'Connell–Wise). The search did not turn up the exact expression e^{Γt/2}. That is just the modulus of e^{−i(M+iΓ/2)t}, a one-line calculation.
- **Search:** "Lee-Wick acausality exponentially growing mode e^{Γt/2} advanced propagation timescale width". Relevant sources:
  - [Lee-Wick Standard Model (GOW 2007)](https://arxiv.org/pdf/0704.1845): the original paper.
  - [Causality as an emergent macroscopic phenomenon: Lee-Wick O(N)](https://arxiv.org/pdf/0805.2156): acausality is invisible on macroscopic scales when LW masses and widths are large.
  - [Unitarity, Lorentz invariance and causality in Lee-Wick theories](https://arxiv.org/pdf/0810.1928): causality is violated over a time scale of order the width.
  - [Dynamics with Infinitely Many Derivatives: The Initial Value Problem](https://arxiv.org/pdf/0709.3968): the LW prescription amounts to a future boundary condition excluding outgoing exponentially growing modes.
  - [Lee-Wick Theories at High Temperature](https://arxiv.org/pdf/0902.1585)
  - [arXiv 2606.18349](https://arxiv.org/pdf/2606.18349): a 2026 preprint saying a ghost is confined to times much shorter than its inverse width.
- **Verdict:** not worth keeping. It is a trivial reformulation of an assumed sign condition, and the English overclaims.
