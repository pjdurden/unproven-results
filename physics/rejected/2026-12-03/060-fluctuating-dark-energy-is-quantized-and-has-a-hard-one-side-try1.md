# Fluctuating dark energy is quantized and has a hard one-sided floor

- Hypothesis: #60 The cosmological constant fluctuates ([file](../../hypotheses/060-the-cosmological-constant-fluctuates.md), [Lean](../../formal/H060.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [060-fluctuating-dark-energy-is-quantized-and-has-a-hard-one-side-try1.lean](060-fluctuating-dark-energy-is-quantized-and-has-a-hard-one-side-try1.lean)

## Result

For every World satisfying the hypothesis, there is one fixed nonzero coupling `c` with these properties:

* **Size bound at every epoch:** `c² ≤ 100 ρ_M² V`, so `|c| ≤ 10 ρ_M √V`.
* **Quantization:** almost surely, at every epoch, the dark-energy density lies on the lattice `c (n − V)/V` with `n ∈ ℕ`. Its allowed values are discrete, with spacing `|c|/V ≤ 10 ρ_M/√V`.
* **One-sided floor:** almost surely, `c · ρ_Λ ≥ −c²`. In the direction opposite to the sign of `c`, the dark energy can never go past `−|c|`. That value is reached only when the causal past is completely empty. In the other direction there is no such limit.

So the sign-changing dark energy is not symmetric noise. It has a discrete spectrum and a hard wall on one side. The wall is at most `10 ρ_M √V` away, which under FRW scaling stays of order one constant over all of cosmic time.

## How it follows from the hypothesis

1. Take `c = α`, the coupling given by the hypothesis. Clause (2) gives `α²/V ≤ 100 ρ_M²`. Since `V > 0`, this becomes `α² ≤ 100 (ρ_M² V)`.
2. Clause (1) holds almost surely: `ρ_Λ(k) = α (N_k − V_k)/V_k`, where `N_k = cnt k ω` is a natural number. Taking `n = N_k` gives the lattice form.
3. Since `N_k ≥ 0` and `V_k > 0`, we have `(N_k − V_k)/V_k ≥ −1` (lemma `shellFrac_ge`).
4. Multiply step 3 by `α² ≥ 0`. This gives `α · ρ_Λ = α² (N−V)/V ≥ −α²`, on the same almost-sure set as step 2.

## Why the hypothesis is needed

The counterexample `Wbad` uses the same FRW history and the same Poisson sprinkling, but sets the dark energy to `+1000` at epoch 0 and `−1000` at every later epoch.

* There `ρ_M² V = 1` at every epoch, so any admissible `c` has `c² ≤ 100`.
* The sprinkling measure is nonzero, so the almost-sure floors at epochs 0 and 1 must hold for some actual history. That gives `−c² ≤ 1000c` and `−c² ≤ −1000c`.
* If `c < 0`, the first inequality and `c² ≤ 100` force `c ≥ −1/10`. Then `c² ≤ −c/10`, which leads to `c ≥ 0`, a contradiction. The case `c > 0` is symmetric.

So the Result fails there. The floor and the quantization come from the claim that dark energy is a counting fluctuation of spacetime atoms (`N ≥ 0` and `N ∈ ℕ`), with a coupling tied to `ρ_M √V`.

```lean
open MeasureTheory

def Result (w : World) : Prop :=
  ∃ c : ℝ, c ≠ 0 ∧ ∀ k,
    c ^ 2 ≤ 100 * (w.rhoM k ^ 2 * w.V k) ∧
    ∀ᵐ ω ∂w.P, (∃ n : ℕ, w.rhoL k ω = c * (((n : ℝ) - w.V k) / w.V k)) ∧
      -(c ^ 2) ≤ c * w.rhoL k ω
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**MATCH: the English claims more than Result says.**
- Result says three things: a size bound `c² ≤ 100 ρ_M² V`, that ρ_Λ almost surely has the form `c(n−V)/V` for some `n ∈ ℕ`, and the floor `c·ρ_Λ ≥ −c²`.
- The English adds three claims that Result does not contain:
  - The floor "is reached only when the causal past is completely empty."
  - "In the other direction there is no such limit."
  - "The wall… stays of order one constant over all of cosmic time." The FRW scaling bound is not in Result.
- "Discrete spectrum with spacing |c|/V" is also stretched. Result only says ρ_Λ lies on a lattice. It says nothing about which lattice points actually occur.

**FROM_WILD: no.** Clause (1) is used, but only as an assumed form, ρ_Λ = α(N−V)/V with N a count. Everything else follows from N being a natural number, which is an assumption of the model rather than the wild physics:
- The "quantization" is just N ∈ ℕ, a definition.
- The "floor" is just N ≥ 0, so (N−V)/V ≥ −1.
- The size bound is clause (2) multiplied through by V.

None of the substantive content is used: the Poisson statistics, the √V scaling, the sign changes (clause 3), the matter coincidence. So this is a near-restatement of the hypothesis. The result is also physically empty:
- The floor sits at ρ_Λ = −|α| ~ 10 ρ_M √V. With V ~ 10²⁴⁰ in Planck units, that is about 10¹²⁰ times larger than the typical fluctuation (~ρ_M), roughly Planck density.
- The floor is reached only when N = 0, which has probability e^{−V} ≈ e^{−10²⁴⁰}.
- The lattice spacing |α|/V ~ 10⁻¹²⁰ ρ_M is unobservable, and is obviously just "atoms are discrete."

The counterexample `Wbad` only shows that ρ_Λ = ±1000 breaks the bound. That is not a check of anything wild.

**NOVELTY: known.** In Everpresent Λ, ρ_Λ is taken to be proportional to the count fluctuation (N − ⟨N⟩)/V, with N a nonnegative integer Poisson count. Discreteness of N and N ≥ 0 are definitional there. The Λ ~ ±1/√V scaling and the single phenomenological coupling are already in Ahmed–Dodelson–Greene–Sorkin and in the follow-up papers. My search found no paper that states this floor as a result. That is because it is trivial, not because it is new. In the actual models the Gaussian/Poisson regime with N ~ 10²⁴⁰ makes the floor irrelevant.

**Verdict:** not worth keeping. It is a trivial consequence of the integer-count assumption, the English overclaims, and it has no physical content.

Sources:
- [Everpresent Λ, Ahmed–Dodelson–Greene–Sorkin (astro-ph/0209274)](https://arxiv.org/pdf/astro-ph/0209274v1.pdf)
- [ar5iv version](https://ar5iv.arxiv.org/html/astro-ph/0209274)
- [Everpresent Lambda II: Structural Stability (1210.2589)](https://arxiv.org/pdf/1210.2589)
- [Sorkin 2007 talk (0710.1675)](https://www.arxiv.org/pdf/0710.1675)
- [Das, Nasiri, Yazdi review (2304.03819)](https://arxiv.org/html/2304.03819v2)
