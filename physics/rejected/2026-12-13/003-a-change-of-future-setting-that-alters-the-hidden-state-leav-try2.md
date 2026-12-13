# A change of future setting that alters the hidden state leaves the far wing's observed statistics unchanged

- Hypothesis: #3 Retrocausality ([file](../../hypotheses/003-retrocausality.md), [Lean](../../formal/H003.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [003-a-change-of-future-setting-that-alters-the-hidden-state-leav-try2.lean](003-a-change-of-future-setting-that-alters-the-hidden-state-leav-try2.lean)

## Result
In every World satisfying the hypothesis, there is one wing and one change of its setting (the complete past and the other setting held fixed) such that both of these hold:
1. the change alters the law of the hidden state on a non-null set of pasts, and
2. the same change leaves every outcome probability on the other wing unchanged. Here an outcome probability means the Born marginal, which the field `agrees` makes equal to the frequencies the model reproduces.

So the backward-in-time dependence the hypothesis posits always comes from a setting change that the distant experimenter cannot detect. It cannot be used to send a signal to the other wing.

## How it follows from the hypothesis
1. `born_sum_left` and `born_sum_right`: the Born functional is additive in each effect. To show this, expand the Kronecker product entrywise to get `kron (∑ E_x) F = ∑ kron E_x F`. Then pull the sum through `ρ * ·`, through the trace and through the real part.
2. The hypothesis gives one of two cases. Either there are settings `a, a'` on A and `b` on B whose hidden-state laws differ on a non-null set of pasts, or the same holds with the roles of A and B swapped.
3. In the first case, B's marginal for outcome `y` is `∑_x born ρ (effA a x) (effB b y)`. By step 1 this equals `born ρ (∑_x effA a x) (effB b y)`. The POVM normalisation `effA_sum` turns this into `born ρ 1 (effB b y)`, and that value does not depend on `a`. So it is the same for `a` and `a'`.
4. The second case is the mirror image, using `born_sum_right` and `effB_sum`.
5. Putting each case's dependence together with the matching invariance gives `Result`.

## Why the hypothesis is needed
The invariance in part 2 holds in every World. What can fail is part 1: a setting change that actually alters the hidden state. In the world from `notAlways`, the hidden state's law is the fixed point mass at 0 for every setting pair. So no setting change alters it, `Result` fails, and `needs` uses that world. `Result` is logically the hypothesis plus a statement that holds in every World. The content added by the derivation is that the setting changes the hypothesis produces can never be seen from the other wing. That follows from the quantum structure (the Born rule and normalised POVMs), not from the measure theory of the hidden-state kernels.

```lean
open MeasureTheory ProbabilityTheory

/-- Born probability of outcome `y` on wing B, marginalised over wing A's outcome. -/
def marginalB (w : World) (a : Fin w.sA) (b : Fin w.sB) (y : Fin w.kB) : ℝ :=
  ∑ x, born w.rho (w.effA a x) (w.effB b y)

/-- Born probability of outcome `x` on wing A, marginalised over wing B's outcome. -/
def marginalA (w : World) (a : Fin w.sA) (b : Fin w.sB) (x : Fin w.kA) : ℝ :=
  ∑ y, born w.rho (w.effA a x) (w.effB b y)

/-- Some change of one future setting alters the hidden state's law on a non-null
set of pasts, while leaving every outcome probability on the other wing unchanged. -/
def Result (w : World) : Prop :=
  (∃ (a a' : Fin w.sA) (b : Fin w.sB),
      (¬ ∀ᵐ o ∂w.past, w.hidden a b o = w.hidden a' b o) ∧
      ∀ y, marginalB w a b y = marginalB w a' b y) ∨
  (∃ (a : Fin w.sA) (b b' : Fin w.sB),
      (¬ ∀ᵐ o ∂w.past, w.hidden a b o = w.hidden a b' o) ∧
      ∀ x, marginalA w a b x = marginalA w a b' x)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The formal claim in the English text ("some setting change that alters the hidden state also leaves the other wing's Born marginals unchanged") agrees with `Result`. The English then adds two things `Result` does not contain:
  - **Measured frequencies.** It says `agrees` makes the Born marginals equal to the frequencies the model reproduces. But `agrees` is weighted by `∫ choose (a,b) ∂past`. If a setting pair has zero probability, `agrees` says nothing about it, so the Born marginal says nothing about frequencies there. `Result` speaks only about Born marginals.
  - **No signalling.** "It cannot be used to send a signal" is an interpretation. `Result` says nothing about signalling at the level of the hidden variables or the outcomes. Even the stated property is weak: every setting change leaves the far wing's Born marginals unchanged, not only the ones that alter the hidden state. So the "So…" sentence goes beyond the formal result.
- **FROM_WILD:** No. The write-up admits this: `Result` is just `Hypothesis` joined to a statement that holds in every `World`. That statement is the standard no-signalling theorem of quantum mechanics: sum the Born rule over one side's outcomes, use the normalisation `∑ effA a x = 1`, and you get `born ρ 1 F`, which does not depend on `a`. The retrocausal kernels `hidden` play no part in the invariance. The hypothesis is only carried along as the first conjunct. `needs` succeeds only because `Result` copies the hypothesis, not because anything is derived from it. Fields such as `Precedes`/`Spacelike`, `choose`, `respond`, `agrees`, and the measure theory are never used. The derivation contains no physics about retrocausality.
- **NOVELTY:** Known. The Born marginal not depending on the distant setting is the textbook no-signalling theorem (Ghirardi–Rimini–Weber 1980, Eberhard 1978). The retrocausality literature already treats no-signalling as a constraint such models must meet. Evans–Price–Wharton build a model where hidden variables depend on future settings and discuss this. Others argue that retrocausal causal models need fine-tuning to explain no-signalling (Wood–Spekkens 2015). Pairing "hidden variables depend on future settings" with "observable statistics are no-signalling" is the stated starting point of that whole programme. My one search found no source that frames it in exactly this form, but the content is standard. Searched: "retrocausal hidden variable no-signalling Born marginal independent of distant setting Price Wharton".
- **Verdict:** Not worth keeping. It is a trivial conjunction of the hypothesis with known quantum no-signalling, plus an English gloss that overstates it.

Sources:
- [Price 2010, arXiv:1002.0906](https://www.arxiv.org/pdf/1002.0906v3)
- [Price & Wharton, Dispelling the Quantum Spooks (arXiv:1307.7744)](https://ar5iv.labs.arxiv.org/html/1307.7744)
- [Quantum causal models, faithfulness and retrocausality (arXiv:1506.08925)](https://arxiv.org/pdf/1506.08925)
- [Price & Wharton, Disentangling the Quantum World (arXiv:1508.01140)](https://ar5iv.arxiv.org/html/1508.01140)
- [arXiv:2205.06070](https://web3.arxiv.org/pdf/2205.06070)
- [arXiv:2309.10969](https://arxiv.org/pdf/2309.10969v1)
- [arXiv:2406.04571](https://pdf.arxiv.org/pdf/2406.04571)
- [arXiv:2501.11064](https://pdf.arxiv.org/pdf/2501.11064)
- [Extending Bell's Theorem: Nonlocality via Measurement Dependence (arXiv:2602.11300)](https://arxiv.org/html/2602.11300v1)
