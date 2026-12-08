# A single binary element can have at most one bit of experience

- Hypothesis: #96 Consciousness is integrated information ([file](../../hypotheses/096-consciousness-is-integrated-information.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [096-a-single-binary-element-can-have-at-most-one-bit-of-experien-try2.lean](096-a-single-binary-element-can-have-at-most-one-bit-of-experien-try2.lean)

## Result
Take any system made of one binary element. Its stochastic mechanism can be anything, and it can be in either state. If its integrated information is nonzero, then it has experience, and the quantity of that experience is positive and at most `log 2` (one bit). No wiring of one element gives more than one bit of experience, whatever its noise, bias or self-coupling.

## How it follows from the hypothesis
1. Take system `i` with `Φ > 0`. The hypothesis says `i` is conscious and `quantity i = Φ(sys i)`, so the quantity is positive.
2. A one-element system has only one admissible directed cut, `M = univ`, which severs the self-loop. So `Φ ≤ φ(univ)` (`bigPhi_le_cut`).
3. `φ` is a minimum, so it is at most the effect-side loss (`min_le_right`).
4. Under the full cut, the element's ON-probability becomes `(p(ON) + p(OFF))/2` (`cut_one`). The actual input is one of the two inputs being averaged, and all probabilities lie in `[0,1]`. So for every next state `y`, the intact effect repertoire satisfies `P(y) ≤ 2·Q(y)` (`tpm1`, `effect_bound`).
5. Suppose `P ≤ 2Q` and `0 ≤ P ≤ 1`. Then each term `P·log(P/Q)` is at most `log 2`. When `P = 0` the term is 0, and otherwise `log(P/Q) ≤ log 2`. So the intrinsic difference is at most `log 2` (`idiff_le_log2`).
6. Steps 2 to 5 give `Φ ≤ log 2` for every one-element system (`effect_bound'`, `bigPhi_one_elem`). With step 1, the quantity of experience is at most `log 2`.

## Why the hypothesis is needed
The phenomenal quantity is a free field of the world. In the world `wLoud`, every system is the self-copying bit, so `Φ > 0`, but each one reports a quantity of 10. That is more than `log 2`, so Result fails there. Only the IIT identity "quantity = Φ" carries the structural bound on Φ over to experience.

```lean
/-- Every single-element system with nonzero integrated information has experience,
of positive quantity, and that quantity never exceeds one bit (`log 2` nats),
whatever its (possibly noisy) mechanism and current state. -/
def Result (w : World) : Prop :=
  ∀ i : ℕ, (w.sys i).n = 1 → 0 < bigPhi (w.sys i) →
    w.conscious i ∧ 0 < w.quantity i ∧ w.quantity i ≤ Real.log 2
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches `Result`: for every one-element system with Φ > 0, the system is conscious, its quantity is above 0, and its quantity is at most log 2. "One bit" is log 2 nats, which the text itself points out. The title doesn't claim more than this. The bound is also right for this model: cutting the only element averages its ON-probability over both inputs, so P(y) ≤ 2Q(y) on the effect side, and every term P·log(P/Q) is at most log 2.

- **Not from the wild part.** All the real content is the inequality Φ ≤ log 2 for one-element systems. That comes entirely from the definitions the author chose: a single admissible cut (M = univ), noise that averages over two inputs, a max-based intrinsic difference, and Φ taken as a min with the effect side. It is a fact about the model's math, not about consciousness. The hypothesis does only two trivial jobs:
  - it gives `conscious`;
  - it rewrites `quantity = Φ`.

  So `Result` is just "Φ ≤ log 2 for one-element systems" with Φ relabelled as experience. The "why the hypothesis is needed" world (`wLoud`, quantity 10) only shows that the free field has no link to Φ without the identity. That is true of any identity hypothesis and gives no evidence that the wild part is doing work. The bound is also an artifact of this simplified system-level ID/cut scheme, not of real IIT 4.0, which has more machinery (mechanism-level distinctions, relations, the specific maximal state). It is not a physical prediction.

- **Novelty.** Upper bounds on integrated information as a function of system size are already published: Zaeemzadeh & Tononi, "Upper bounds for integrated information" (arXiv:2305.09826). A bound of log 2 per binary element is an expected, trivial case of that kind of bound. I didn't find this exact Lean-model statement written down, but the idea is standard, and the max-form intrinsic difference makes the single-unit case immediate. Verdict: not worth keeping. It is a restatement of a definitional bound with the hypothesis used decoratively.

Sources:
- [Upper bounds for integrated information (arXiv 2305.09826)](https://arxiv.org/pdf/2305.09826v2.pdf)
- [IIT 4.0: Formulating the properties of phenomenal existence in physical terms (arXiv 2212.14787)](https://arxiv.org/pdf/2212.14787)
- [arXiv 2604.18635](https://arxiv.org/html/2604.18635v2)
