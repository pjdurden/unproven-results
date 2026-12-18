# Assuming linear independence, the zeta zero ordinates form a sum-free set with no rational ratios

- Hypothesis: #5 Linear independence of zeta zeros ([file](../../hypotheses/005-linear-independence-of-zeta-zeros.md), [Lean](../../formal/H005.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [005-assuming-linear-independence-the-zeta-zero-ordinates-form-a-try1.lean](005-assuming-linear-independence-the-zeta-zero-ordinates-form-a-try1.lean)

## Result
Call a zero `s` of the Riemann zeta function an upper nontrivial zero if `0 < Re s < 1`, `Im s > 0` and `ζ(s) = 0`. Under the hypothesis, two statements hold for all such zeros:

1. **Sum-free.** The ordinates form a sum-free set. For any upper nontrivial zeros `s, t, u`, `Im s + Im t ≠ Im u`. The zeros may coincide, so the ordinate of one zero is never twice the ordinate of another.
2. **No rational ratios.** If `q · Im s = Im t` for some rational `q`, then `Im s = Im t`. Two different ordinates never have a rational ratio.

## How it follows from the hypothesis
1. Every ordinate `γ` of an upper nontrivial zero belongs to `zetaZeroOrdinates`, and every element of that set is positive (`ord_pos`, `mem_of_upper`).
2. **Sum-free part.** Suppose `a + b = c` for ordinates `a, b, c`. Because `a` and `b` are positive, `c` differs from both `a` and `b` (`a = b` is allowed).
3. Form the finitely supported rational combination `l = δ_a + δ_b − δ_c`. Its image under the linear-combination map is `a + b − c = 0`. Linear independence then forces `l = 0`.
4. Evaluate `l` at `c`. Since `c ≠ a` and `c ≠ b`, this gives `0 + 0 − 1 = −1`, which is not `0`. This is a contradiction.
5. **Ratio part.** Suppose `q·a = b` with `a ≠ b`. Take `l = q·δ_a − δ_b`. Its image is `q a − b = 0`, so `l = 0`. Evaluating at `b` gives `−1 = 0`, a contradiction.
6. To get the Result, package the imaginary parts of the given zeros as elements of `zetaZeroOrdinates` and apply steps 2 to 5.

## Why the hypothesis is needed
Without the hypothesis, nothing rules out two zeros at heights `γ` and `2γ`, or three heights with `γ₁ + γ₂ = γ₃`. Nothing in Mathlib, and nothing known about where the zeros lie, excludes such coincidences. The two conclusions are exact additive and multiplicative relations among the zeros, and linear independence over ℚ is precisely what excludes them. Both are open problems unconditionally.

```lean
/-- `s` is a nontrivial zero of `ζ` in the critical strip, in the upper half-plane. -/
def IsUpperZero (s : ℂ) : Prop :=
  0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ riemannZeta s = 0

/-- The ordinates of the nontrivial zeros form a sum-free set, and no two distinct
ordinates have a rational ratio. -/
def Result : Prop :=
  (∀ s t u : ℂ, IsUpperZero s → IsUpperZero t → IsUpperZero u → s.im + t.im ≠ u.im) ∧
  (∀ s t : ℂ, IsUpperZero s → IsUpperZero t → ∀ q : ℚ, (q : ℝ) * s.im = t.im → s.im = t.im)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English matches the Lean Result line by line. Sum-free means Im s + Im t ≠ Im u, and s = t is allowed, so it also says "never twice another". No rational ratio means q·Im s = Im t forces Im s = Im t. The English claims nothing beyond that. One small difference is not a mismatch: the hypothesis set is cut out by 0 < Re s < 1, and IsUpperZero uses the same strip, so the two line up.
- **FROM_WILD.** The Result is a direct special case of the hypothesis. Linear independence over ℚ says no nontrivial finite rational relation holds among distinct ordinates. The Result just writes down two such relations, a + b − c = 0 and q·a − b = 0, with two or three terms. The proof is the textbook instantiation: build a finitely supported combination, apply linear independence, and evaluate at one point. Those are 2- and 3-term cases of the definition. The proof uses only the most trivial part of the hypothesis and adds no mathematical content. The "Why the hypothesis is needed" section is correct but empty: of course the full statement implies its own short instances. Nothing new is gained, so this is not worth keeping.
- **NOVELTY.** Anyone who states the LI conjecture can read these off immediately. They are the defining content of "no ℚ-linear relations among the γ's". The literature lists consequences of LI that are actually deeper: Ingham's result on M(x)/√x, Rubinstein–Sarnak / Wintner limiting distributions, Montgomery's work on the prime-counting error, and "the ordinates don't lie in an arithmetic progression". Bateman et al. numerically checked that no such linear relations exist among the first 20 ordinates. I found nothing that states these two corollaries separately, but that is because they are trivial, not because they are new. Searched: "linear independence hypothesis zeta zeros ordinates no rational relation γ1+γ2=γ3 consequence".
- **Sources:**
  - https://arxiv.org/pdf/2311.04860 (effective LI conjecture; lists consequences of LI)
  - https://arxiv.org/pdf/1208.2684 and https://arxiv.org/pdf/1109.1788 (LI implies the ordinates avoid arithmetic progressions)
  - https://arxiv.org/html/2309.00567v2 (Wintner/Montgomery under RH+LI)
  - https://personal.math.ubc.ca/~gerg/slides/Toronto-7Oct11.pdf (Grand Simplicity Hypothesis overview)
  - https://arxiv.org/pdf/1209.3843 (source given in the hypothesis)
