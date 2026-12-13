# The fluctuating cosmological constant is capped on one side and unbounded on the other, with the same orientation at every epoch

- Hypothesis: #60 The cosmological constant fluctuates ([file](../../hypotheses/060-the-cosmological-constant-fluctuates.md), [Lean](../../formal/H060.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [060-the-fluctuating-cosmological-constant-is-capped-on-one-side-try1.lean](060-the-fluctuating-cosmological-constant-is-capped-on-one-side-try1.lean)

## Result

In any World satisfying the hypothesis there is one fixed orientation σ, equal to +1 or -1, that applies at every epoch k:

1. **Capped side.** Almost surely, whenever σ·ρΛ(k) < 0, we have ρΛ(k)² ≤ 100 · ρM(k)² · V(k). So on this side the dark energy can never exceed 10 · ρM · √V in size.
2. **Unbounded side.** For every level M, the event σ·ρΛ(k) > M has strictly positive probability. So on the other side the dark energy goes past any bound with nonzero probability.

The fluctuating Λ is therefore not symmetric noise. Its distribution is skewed, and the skew points the same way throughout cosmic history.

## How it follows from the hypothesis

1. Take α ≠ 0 from the hypothesis. Set σ = sign(α), so that σα = |α| > 0 (`main`, which splits on `α < 0` or `α > 0`).
2. Clause (2) gives α²/V ≤ 100 ρM². Multiplying by V > 0 gives α² ≤ 100 ρM² V (`hα2` in `core`).
3. Capped side. Almost surely ρΛ = α·x, where x = (N − V)/V. Since N, the number of atoms in the causal past, is at least 0, we get x ≥ −1. If σρΛ < 0, then σα·x < 0, and σα > 0 forces x < 0. So −1 ≤ x < 0, hence x² ≤ 1, and ρΛ² = α²x² ≤ α² ≤ 100 ρM² V.
4. Unbounded side. Choose a natural number n > V + V|M|/(σα). Then σα(n − V)/V > |M| ≥ M (`key`).
5. Consider the "spike" history: no atoms in shells 0..k−1 and n atoms in shell k. Clause `law` gives this cylinder probability ∏ poisL(dV i, s i). Each factor is positive because every shell volume dV i > 0 (`dV_pos`, which uses V 0 > 0 and the strict growth of V). So the cylinder has positive probability.
6. On this cylinder, cnt k = n (`cnt_of_zero`). So every history in it lies either in {σρΛ > M} (by steps 3 and 4) or in the null set where clause (1) fails (`ae_iff`). Using monotonicity and subadditivity of the measure, P{σρΛ > M} ≥ P(cylinder) > 0.

## Why the hypothesis is needed

The skew comes entirely from the claim that Λ is a Poisson count of spacetime atoms. That count is bounded below by zero, which caps one side, and is unbounded above, which leaves the other side open. Nothing in the bare `World` structure forces this. In the world `W0`, where ρΛ ≡ 0, every World axiom holds, yet for either σ the set {σρΛ > 0} is empty and so has probability 0. The Result therefore fails there (`needs`).

```lean
open MeasureTheory

/-- A history with all atoms of the first `k+1` shells placed in shell `k`. -/
def spike (k n : ℕ) (i : ℕ) : ℕ := if i = k then n else 0

/-- One fixed orientation `σ = ±1` for all epochs: on the side `σ ρΛ < 0` the dark energy
is capped by `ρΛ² ≤ 100 ρM² V`, while on the side `σ ρΛ > 0` it exceeds every level `M`
with positive probability. -/
def Result (w : World) : Prop :=
  ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ k : ℕ,
    (∀ᵐ ω ∂w.P, σ * w.rhoL k ω < 0 → w.rhoL k ω ^ 2 ≤ 100 * w.rhoM k ^ 2 * w.V k) ∧
    (∀ M : ℝ, 0 < w.P {ω | M < σ * w.rhoL k ω})
```

## Check report (separate AI call)
MATCH: YES

FROM_WILD: NO

NOVELTY: KNOWN

NOTES:

**Match.** The two numbered clauses in the English say what `Result` says. The capped side is "a.e., σρΛ<0 → ρΛ² ≤ 100ρM²V", which is |ρΛ| ≤ 10ρM√V. The unbounded side is "∀M, P{σρΛ > M} > 0". In both, σ is fixed across all epochs. The closing line ("not symmetric noise… distribution is skewed") goes slightly beyond the formal statement, because `Result` is about the support, not skewness or moments. Still, the support really is asymmetric, so I count it as interpretation, not an extra claim.

One problem with the framing: the "cap" means nothing physically. The typical size is |α|/√V ≈ ρM. The cap is 10ρM√V, which is about √V ≈ 10¹²⁰ times that typical size in Planck units. Calling one side "capped" suggests an asymmetry you could observe, and there isn't one.

**From wild: NO.** Once clause (1) says ρΛ = α·(N−V)/V with N Poisson, the whole result is textbook Poisson support:
- N ≥ 0 gives x ≥ −1, so σρΛ ≥ −|α| on the capped side.
- N is unbounded above, and every cylinder has positive mass, so the other side is unbounded.
- Clause (2) only turns |α| into the √V-inflated bound, and clause (3) (sign changes) isn't used at all.
- "Same orientation at every epoch" holds only because α is one constant, which is built into the formalization.

So the result is an elementary fact about an affine function of a Poisson variable, with the hypothesis plugged in. It does not test the "dark energy is spacetime-atom noise" idea.

The physics is also off. In Sorkin's Everpresent Λ, the Poisson fluctuation is in V (Λ is conjugate to V, giving δΛ ~ ±1/√V with an essentially random sign). Writing Λ ∝ (N−V)/V is a modelling choice made in the Lean encoding. In the regime that matters (V ~ 10²⁴⁰), the Poisson count is effectively Gaussian, so any skew of order 1/√V is unobservable.

**Novelty: KNOWN.** That a Poisson count is bounded below and unbounded above is standard. In the literature, Ahmed & Sorkin's Everpresent Λ II says the sign is "purely random… though with a slight bias toward positive values", which is the same small asymmetry. Searched: "Sorkin fluctuating cosmological constant causal set Poisson fluctuation asymmetric sign distribution".

**Verdict:** not worth keeping. It's a trivial consequence of the encoding, and the advertised asymmetry is physically empty.

Sources:
- [Ahmed, Dodelson, Greene, Sorkin – Everpresent Λ (astro-ph/0209274)](https://arxiv.org/abs/astro-ph/0209274)
- [Ahmed & Sorkin – Everpresent Lambda II: Structural Stability (1210.2589)](https://arxiv.org/pdf/1210.2589)
- [Sorkin – Is the cosmological "constant" a nonlocal quantum residue of discreteness? (0710.1675)](https://www.arxiv.org/pdf/0710.1675)
- [Das, Nasiri, Yazdi (2304.03819)](https://arxiv.org/html/2304.03819v2)
