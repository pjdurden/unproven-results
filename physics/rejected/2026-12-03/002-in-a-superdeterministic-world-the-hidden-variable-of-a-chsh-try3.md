# In a superdeterministic world, the hidden variable of a CHSH-violating test cannot be a function of the settings

- Hypothesis: #2 Superdeterminism ([file](../../hypotheses/002-superdeterminism.md), [Lean](../../formal/H002.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [002-in-a-superdeterministic-world-the-hidden-variable-of-a-chsh-try3.lean](002-in-a-superdeterministic-world-the-hidden-variable-of-a-chsh-try3.lean)

## Result
Take a world that satisfies the hypothesis, and take any Bell test in it that violates the CHSH inequality. Then the hidden variable λ of that test is not almost surely a function of the setting pair (a, b). This holds for every function k of the settings, whatever its values and whether or not it is measurable. Superdeterminism needs λ to be correlated with the settings, but that correlation can never become complete. Even after the settings are fixed, λ still has to vary at random.

This is surprising because, for a local deterministic model alone, the most extreme conspiracy λ = k(a, b) is the easiest way to violate CHSH. If λ = (a, b), each outcome can be any function of both settings, and CHSH can reach its algebraic maximum of 4. The hypothesis rules this out only because it also requires the statistics to be exactly quantum.

## How it follows from the hypothesis
1. **The settings fix the outcomes.** Local determinism gives A = F(a, λ) and B = G(b, λ) almost surely. If also λ = k(a, b) almost surely, then A = f(a, b) and B = g(a, b) almost surely, where f(i, j) = F(i, k(i, j)) and g(i, j) = G(j, k(i, j)). This step is `no_function`.
2. **Every conditional probability is 0 or 1.** P(x, y | i, j) equals 1 when (f(i, j), g(i, j)) = (x, y) and 0 otherwise. The proof shows that, up to a null set, the joint event equals either the setting event or the empty set. It then uses the fact that every setting pair has positive probability. This is `obs_det`.
3. **Quantum statistics cannot signal.** The two spectral projections add up to the identity: (1 + O)/2 + (1 − O)/2 = 1 (`proj_add`). So when the Born probabilities are summed over one side's outcome, the result does not depend on that side's observable (`bornNum_addA/B`, `born_addA/B`). Under quantum statistics, Alice's marginal P(x | i, j) therefore does not depend on j, and Bob's marginal does not depend on i.
4. **The outcome tables become local.** A marginal that is 0 or 1 and does not depend on the remote setting forces f(i, j) = f(i, j') and g(i, j) = g(i', j) (`hf` and `hg` in `det_false`).
5. **CHSH cannot be violated.** Now E(i, j) = α_i β_j with α_i, β_j ∈ {±1}. The CHSH combination αβ + αβ' + α'β − α'β' then has absolute value at most 2 (`chsh_bound`). This contradicts the assumed violation.

## Why the hypothesis is needed
In the world `mkWorld (fun _ => 0)`, the hidden variable is the constant 0, so it is trivially a function of the settings. That world uses the statistics of the frozen quantum model, so its test `e0` gives CHSH = 2.8 > 2 (`bell'`). The Result therefore fails there (`needs`). This world does not satisfy local determinism: with a constant λ, the outcomes are not functions of the local setting alone.

Quantum statistics are also essential. Step 3 is the only step that excludes a PR-box-type model with λ = (a, b), which is local deterministic and violates CHSH. This last point is an informal remark and is not formalized here.

```lean
open MeasureTheory

/-- In every CHSH-violating test, the hidden variable is not almost surely a function of the
pair of settings. -/
def Result (w : World) : Prop :=
  ∀ e : w.Exp, BellViolation (w.test e) →
    ∀ k : Fin (w.test e).mA × Fin (w.test e).mB → ℝ,
      ¬ (∀ᵐ ω ∂w.μ, (w.test e).lam ω = k ((w.test e).a ω, (w.test e).b ω))
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The headline sentence matches `Result`: in every CHSH-violating test, for every function k of the settings, λ is not almost surely equal to k(a, b). The surrounding text claims more than that.
  - "That correlation can never become complete" goes too far. `Result` only says λ is not a function of (a, b). It does not stop the settings from being a function of λ. `FixedByInitialData` even makes both a and b functions of the same initial data. So in that direction the correlation can be total.
  - "λ still has to vary at random" reads extra meaning into a statement that only rules out a.s. functional dependence.
  - The PR-box remark, which the claim admits is not formalized, is context outside the theorem and is not checked.
- **FROM_WILD.** The proof by its own account uses only two parts of the hypothesis: local determinism (A = F(a, λ), B = G(b, λ)) and no-signaling, which follows from the quantum statistics (`proj_add`). It never uses the part that makes the hypothesis wild, `¬SettingIndependent`. It never uses `FixedByInitialData` or anything about initial data either. Strip those away and what remains is a known lemma. If λ = k(a, b), the outcomes become deterministic functions of (a, b). A deterministic table that cannot signal must factor into local parts. Local deterministic correlations satisfy CHSH ≤ 2. Every step is standard, and nothing specific to superdeterminism is involved. The `notAlways` / "needs" counterexample only shows the assumptions are not empty. It does not show the wild assumption carries any weight.
- **NOVELTY.** "Deterministic no-signaling correlations are local; nonlocal correlations must be random" is a known result. It appears in Masanes, Acín and Gisin, "General properties of nonsignaling theories", PRA 73, 012112 (2006), in the section on nonlocality and randomness. Later work on deterministic models restates it. The Lean result is that lemma with λ substituted for a function of the settings. Search: "deterministic no-signaling correlations are local; nonlocal correlations must be random Masanes Acin Gisin".
- **Verdict.** Not worth keeping. The formalization is valid, but it is a disguised special case of a 2006 lemma and does not depend on superdeterminism.

Sources:
- [Masanes, Acín, Gisin – General properties of Nonsignaling Theories (quant-ph/0508016)](https://arxiv.org/pdf/quant-ph/0508016)
- [When Quantum Nonlocality Does Not Play Dice (2408.03665)](https://arxiv.org/pdf/2408.03665)
- [No-signaling, perfect bipartite dichotomic correlations and local randomness (1108.3926)](https://ar5iv.arxiv.org/html/1108.3926)
