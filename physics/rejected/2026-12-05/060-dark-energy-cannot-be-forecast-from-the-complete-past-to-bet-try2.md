# Dark energy cannot be forecast from the complete past to better than 5% of the matter density

- Hypothesis: #60 The cosmological constant fluctuates ([file](../../hypotheses/060-the-cosmological-constant-fluctuates.md), [Lean](../../formal/H060.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [060-dark-energy-cannot-be-forecast-from-the-complete-past-to-bet-try2.lean](060-dark-energy-cannot-be-forecast-from-the-complete-past-to-bet-try2.lean)

## Result

Fix any epoch k and any forecasting rule F. F may use the complete record of spacetime atoms in every shell of the causal past up to epoch k. That record also fixes the whole dark-energy history up to k. With positive probability, the dark energy at epoch k+1 differs from F's forecast by at least ρM(k+1)/20, which is 5% of the ambient density at that epoch.

So no deterministic rule fixes the dark energy from its past, even approximately. This rules out a cosmological constant and any model whose next value of ρΛ is a function of the past. The forecast error that cannot be avoided is set by the matter density, not by the tiny one-atom scale |α|/V.

## How it follows from the hypothesis

1. **Every finite pattern of counts has positive probability** (`dV_pos'`, `cylPos`). The `law` field gives every finite pattern of shell counts the probability `ofReal(∏ poisL(dV i)(s i))`. The shell volumes `dV V i` are positive because V is positive and increasing. So every such pattern has positive probability.
2. **Choosing the size of the next shell count** (`hm`, `hm2`). Let m = ⌈√V(k+1)⌉. Then m² ≥ V(k+1).
3. **Two futures with the same past** (`past_cyl`, `cnt_cyl`, `sum_sOne`). Take two patterns. In the first, every shell up to k+1 is empty. In the second, shells 0 to k are empty and shell k+1 holds m atoms. Both patterns have the same past record, so F gives the same forecast for both. The atom count at epoch k+1 is 0 in the first pattern and m in the second.
4. **The two futures differ by at least ρM/10** (`hdiff`, `sqBound`). Clause (1) holds outside a set of probability zero. There the two values of ρΛ(k+1) are α(0−V)/V and α(m−V)/V, which differ by αm/V. The square of that gap is (α²/V)(m²/V). This is at least α²/V by step 2, and at least ρM²/100 by clause (2), the comparability claim. So |αm/V| ≥ ρM/10.
5. **The triangle inequality** (`hor`). If the forecast were within ρM/20 of both values, the two values would be less than ρM/10 apart. That contradicts step 4. So for at least one of the two patterns the forecast error is at least ρM/20.
6. **From patterns to histories** (`key`). That pattern's cylinder lies inside the event {error ≥ ρM/20}, apart from the set where clause (1) fails, which has probability zero. So the event has at least the cylinder's probability, which is positive by step 1.

## Why the hypothesis is needed

`needs` uses W0. W0 has the same FRW history, the same Poisson sprinkling and the same law, but its dark energy is zero everywhere. There the rule F = 0 forecasts exactly, so the event in Result is empty. The same failure happens in any world where the dark energy is almost surely a function of the past atom record.

Each part of the hypothesis has a role:
- Clause (1), the Poisson-noise origin with α ≠ 0, makes ρΛ(k+1) depend on atoms that have not been sprinkled yet.
- The `law` makes both futures possible with positive probability.
- Clause (2), comparability, scales the one-atom gap |α|/V up to a gap of order ρM. With a very small coupling the forecast error could be pushed well below 5% of ρM, and the conclusion would fail.

```lean
/-- The complete atom record of the causal past at epoch `k`: the shell counts `ω 0, ..., ω k`,
with later shells blanked out. -/
def pastRec (k : ℕ) (ω : ℕ → ℕ) : ℕ → ℕ := fun i => if i ≤ k then ω i else 0

/-- No forecasting rule `F`, even one fed the complete atom record of the present causal past
(which fixes the whole past dark-energy history), predicts the next epoch's dark energy to
within 5% of the ambient density: the error is at least `ρM/20` with positive probability. -/
def Result (w : World) : Prop :=
  ∀ (k : ℕ) (F : (ℕ → ℕ) → ℝ),
    0 < w.P {ω | w.rhoM (k + 1) / 20 ≤ |w.rhoL (k + 1) ω - F (pastRec k ω)|}
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH: NO.** The English goes further than Result. Result only says this: for every k and every F, the set of histories where the error is at least ρM(k+1)/20 has positive P-measure. The English adds two claims Result does not contain:
  - "This rules out a cosmological constant and any model whose next value of ρΛ is a function of the past." That is a statement about other models. Result is a fact inside a world that already satisfies Hypothesis, so it rules nothing out.
  - The headline "cannot be forecast … to better than 5%" sounds like a typical-error bound. Result only gives positive probability. The witness cylinders are extreme: every shell up to k+1 empty, or ~√V atoms placed in one shell with everything earlier empty. Their probabilities are around e^{−V} with V ~ t⁴ in Planck units, roughly e^{−10^{240}} today. So "positive probability" is technically true but physically empty. Any forecast F is wrong by ρM/20 only on sets of essentially zero measure, so the "unavoidable error" is not shown to be typical.
- **FROM_WILD: NO.**
  - Clause (1) says ρΛ(k+1) is α times a fluctuation that depends on the fresh shell count ω(k+1). Under `law`, that count is independent of the past and every value has positive mass, so ρΛ(k+1) is not a function of the past. That follows from Poisson independent increments, not from anything new.
  - Clause (2) says the fluctuation amplitude is about ρM. Result then rescales the one-atom gap by m ≈ √V to get a gap of order ρM.
  - So Result just restates the hypothesis's definitions: a nonzero noise term with amplitude ρM, driven by independent increments, can't be predicted from the past to within a fixed fraction of ρM. The physical content (causal-set discreteness behind Λ) does no work beyond fixing the noise amplitude, which clause (2) assumes outright. The `needs` counterexample (ρΛ ≡ 0) only shows that a nonzero noise term is needed, and that is trivial.
- **NOVELTY: KNOWN.** Ahmed–Dodelson–Greene–Sorkin model Λ as a stochastic process (a random walk in their simulations), with fresh fluctuations of size about 1/√V at each step. Being unpredictable from the past is built into that model, not a new result. Barrow (gr-qc/0612128) also argues that the simple Poisson model is strongly constrained relative to the CDM density, which further weakens the value of a formal restatement.
- **Verdict:** not worth keeping. It is a definitional restatement whose probability claim is vacuous at physical scales, and the English overstates it.
- Search run: "Ahmed Dodelson Greene Sorkin everpresent Lambda stochastic fluctuation unpredictable causal set".

Sources:
- [Everpresent Λ (astro-ph/0209274)](https://arxiv.org/abs/astro-ph/0209274)
- [ar5iv version](https://ar5iv.labs.arxiv.org/html/astro-ph/0209274)
- [A Strong Constraint on Ever-Present Lambda (gr-qc/0612128)](https://arxiv.org/pdf/gr-qc/0612128)
- [Sorkin, 0710.1675](https://www.arxiv.org/pdf/0710.1675)
- [Aspects of Everpresent Λ (I), 2304.03819](https://arxiv.org/pdf/2304.03819)
