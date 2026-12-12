# Near the Planck scale, the return probability grows like the two-dimensional 1/σ law, up to arbitrarily small power corrections

- Hypothesis: #16 Spacetime becomes two-dimensional at short distance ([file](../../hypotheses/016-spacetime-becomes-two-dimensional-at-short-distance.md), [Lean](../../formal/H016.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [016-near-the-planck-scale-the-return-probability-grows-like-the-try1.lean](016-near-the-planck-scale-the-return-probability-grows-like-the-try1.lean)

## Result
Take a world whose spectral dimension falls to 2 at short distances. Then its heat-kernel return probability `P(σ)` scales like `1/σ` as `σ → 0⁺`, up to any small power. Precisely:

* for every exponent `a > 1` there are `δ > 0` and `C` with `σ^a · P(σ) ≤ C` for all `0 < σ < δ`;
* for every exponent `a < 1` there are `δ > 0` and `c > 0` with `c ≤ σ^a · P(σ)` for all `0 < σ < δ`.

So the short-distance divergence of `P` is pinned between `σ^{-a}` for every `a < 1` and every `a > 1`. That is the `1/σ` behaviour of flat two-dimensional diffusion. It is much softer than the `1/σ²` divergence of four-dimensional spacetime, even though the same world has `d_S → 4` at large `σ`.

## How it follows from the hypothesis
1. Fix `a` and set `f(σ) = σ^a P(σ)`. Using `P_deriv` and the power rule, `f'(σ) = a σ^{a-1} P + σ^a P'`. This equals `σ^{a-1} (a P + σ P')`.
2. By definition `d_S = -2σP'/P`, and `P > 0`. So `d_S(σ) < 2a` gives `aP + σP' > 0`, which makes `f' > 0`. Likewise `d_S(σ) > 2a` makes `f' < 0`.
3. Suppose `a > 1`. Since `d_S → 2 < 2a` as `σ → 0⁺`, the condition `d_S < 2a` holds on some interval `(0, u)`. For `a < 1`, since `2a < 2`, the condition `d_S > 2a` holds on some interval `(0, u)`.
4. By the mean value theorem (`monotoneOn_of_deriv_nonneg` / `antitoneOn_of_deriv_nonpos`), `f` is monotone on `(0, u)` when `a > 1` and antitone there when `a < 1`.
5. Take `δ = u/2`. For `σ < u/2`, monotonicity gives `f(σ) ≤ f(u/2)` in the first case and `f(σ) ≥ f(u/2) > 0` in the second.

## Why the hypothesis is needed
The four-dimensional world `w2` has `P = 1/σ²`. It satisfies every axiom of `World`, but the bound fails for `a = 3/2`. Put `σ = s²`. Then `σ^{3/2} P(σ) = s³/s⁴ = 1/s`, and this grows without bound as `s → 0`. So no constant `C` works. The `1/σ` scaling comes only from the short-distance fall of the spectral dimension, not from the long-distance four-dimensionality.

```lean
/-- Short-distance return probability obeys the 2D law `P ~ 1/σ` up to arbitrarily
small power corrections: bounded above by `C σ^(-a)` for every `a > 1` and below by
`c σ^(-a)` (with `c > 0`) for every `a < 1`, for all small diffusion times. -/
def Result (w : World) : Prop :=
  (∀ a : ℝ, 1 < a → ∃ δ > 0, ∃ C : ℝ, ∀ σ ∈ Set.Ioo 0 δ, σ ^ a * w.P σ ≤ C) ∧
  (∀ a : ℝ, a < 1 → ∃ δ > 0, ∃ c > 0, ∀ σ ∈ Set.Ioo 0 δ, c ≤ σ ^ a * w.P σ)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English text says what the Lean `Result` says. Both state the upper bound σ^a·P ≤ C for every a > 1 and the lower bound c ≤ σ^a·P with c > 0 for every a < 1, on some interval (0, δ). The extra remarks are true and are not extra claims about this world: the 1/σ² comparison, and the check that `w2` fails at a = 3/2.
- **FROM_WILD: NO, because the Result restates the hypothesis.** The spectral dimension is defined as d_S = −2 d log P / d log σ. So "d_S → 2 as σ → 0⁺" says the log-derivative of P tends to −1. Integrating that gives log P / log σ → −1, which is P = σ^(−1+o(1)), and that is all the Result says. The proof is the textbook calculus step from "a log-derivative has a limit" to "the function grows like a power up to o(1)". It uses a monotonicity argument and the mean value theorem, with nothing else. The hypothesis is used, but only by unpacking its own definition. Nothing physical about two-dimensional reduction is learned, and no other part of `World` takes part (`ir_four` is never used). The "why the hypothesis is needed" counterexample only shows that a 4D world is not a 2D world, which is trivial. The Result is a weaker form of the hypothesis: it does not even imply d_S → 2 back.
- **NOVELTY: KNOWN.** The literature defines the spectral dimension as the scaling exponent of the return probability, K(x,x;s) ~ (4πs)^(−d_S/2). Carlip's reviews state this directly, as does the CDT literature, where in flat space P(σ) ~ σ^(−d/2) and "d_S is the scaling dimension of P(σ)". So "d_S → 2 implies P ~ 1/σ up to small powers" is the definition read in reverse. It is not a new result.
- **Search:** "spectral dimension return probability P(σ) ~ σ^{-d_S/2} dimensional reduction Carlip". Relevant hits:
  - [arXiv:1605.05694 (Carlip 2016 essay)](https://ar5iv.arxiv.org/html/1605.05694): K(x,x;s) ∼ (4πs)^(−d_S/2)
  - [arXiv:1904.04379 (Carlip 2019 review)](https://ar5iv.arxiv.org/html/1904.04379)
  - [arXiv:1202.2710 (CDT toy models)](https://ar5iv.labs.arxiv.org/html/1202.2710): d_S as the scaling dimension of P(σ)
  - [arXiv:2112.01429](https://arxiv.org/pdf/2112.01429)
  - [arXiv:2111.05018](https://arxiv.org/pdf/2111.05018)
- **Verdict:** not worth keeping. It is a correct but tautological unpacking of the spectral-dimension definition.
