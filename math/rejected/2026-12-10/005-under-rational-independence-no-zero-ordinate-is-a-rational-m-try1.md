# Under rational independence, no zero ordinate is a rational multiple of another or the sum of two others

- Hypothesis: #5 Linear independence of zeta zeros ([file](../../hypotheses/005-linear-independence-of-zeta-zeros.md), [Lean](../../formal/H005.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [005-under-rational-independence-no-zero-ordinate-is-a-rational-m-try1.lean](005-under-rational-independence-no-zero-ordinate-is-a-rational-m-try1.lean)

## Result

Call `s` an upper critical zero if `0 < Re s < 1`, `Im s > 0` and `ζ(s) = 0`. For all upper critical zeros `s, t, u`:

1. If `Im s ≠ Im t`, then `Im s` is not a rational multiple of `Im t`. Equivalently, the ratio of two distinct positive zero ordinates is irrational. For example, no zero sits at exactly twice or three halves the height of another.
2. `Im s + Im t ≠ Im u`. No positive ordinate is the sum of two positive ordinates. This includes the case `s = t`, so no ordinate is twice another.

## How it follows from the hypothesis

1. Each upper critical zero `s` gives an element `Im s` of `zetaZeroOrdinates`. This is the `mem_of_zero` lemma.
2. Linear independence over `ℚ` says the following. If a finitely supported `ℚ`-combination `l` of these ordinates sums to `0` in `ℝ`, then `l = 0`. This is `linearIndependent_iff`.
3. Ratio claim. Suppose `Im s = q · Im t` with `Im s ≠ Im t`. Then the indices `i = Im s` and `j = Im t` are different. Take `l = δ_i - q·δ_j`. Its combination is `Im s - q·Im t = 0`, so step 2 gives `l = 0`. But at `i` we get `l(i) = 1 - 0 = 1`, which is a contradiction.
4. Sum claim. Suppose `Im s + Im t = Im u`. Since both summands are positive, `Im u` is strictly larger than each of them. So the index `k = Im u` differs from `i` and from `j`, while `i` and `j` may be equal. Take `l = δ_i + δ_j - δ_k`. Its combination is `Im s + Im t - Im u = 0`, so `l = 0`. But at `k` we get `l(k) = 0 + 0 - 1 = -1`, which is a contradiction. Using a finitely supported function means the case `i = j` needs no separate argument.

## Why the hypothesis is needed

Both statements are open problems about the actual zeros of ζ. Mathlib knows nothing about where the zeros lie beyond basic non-vanishing results. Nothing in it excludes one ordinate being exactly twice another, a fixed rational multiple of another, or the sum of two others. The hypothesis is the only input that rules out every rational relation among ordinates. The proof uses it twice: once for a two-term relation and once for a three-term relation.

```lean
/-- `s` is a nontrivial zero of ζ in the open critical strip, in the upper half plane. -/
def UpperCriticalZero (s : ℂ) : Prop :=
  0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ riemannZeta s = 0

def Result : Prop :=
  (∀ s t : ℂ, UpperCriticalZero s → UpperCriticalZero t → s.im ≠ t.im →
      ∀ q : ℚ, s.im ≠ (q : ℝ) * t.im) ∧
  (∀ s t u : ℂ, UpperCriticalZero s → UpperCriticalZero t → UpperCriticalZero u →
      s.im + t.im ≠ u.im)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **Match.** The English matches Result exactly. Clause 1 says distinct positive ordinates have irrational ratios, which is the same as Im s ≠ q·Im t for every rational q. Clause 2 says no ordinate is the sum of two others, with s = t allowed, so no ordinate is twice another either. The English adds nothing beyond that.

**From wild: no.** Result is an immediate special case of the hypothesis. Linear independence over ℚ rules out every nontrivial finite ℚ-relation among the ordinates. Result just applies that to one two-term relation (γ − qγ' = 0) and one three-term relation with coefficients ±1 (γ + γ' − γ'' = 0). This is exactly the "restatement / special case" situation, and the hypothesis is only used in a trivial, instantiated way. The only care needed is checking that the indices are distinct (γ ≠ γ' in clause 1, and γ'' larger than both summands in clause 2), which is bookkeeping. Nothing about ζ beyond the definitions is used. The proof would work for any linearly independent set of positive reals.

**Novelty: known.** That LI excludes all rational relations among ordinates is the definition itself, and it is treated as folklore. Related work states and tests these relations directly:
- [arXiv 2007.14537](https://arxiv.org/pdf/2007.14537) links oscillation results to integral linear relations among the ordinates.
- [Martin's slides](https://personal.math.ubc.ca/~gerg/slides/Toronto-7Oct11.pdf) note numerical checks that the first 20 ordinates satisfy no relation with coefficients in {−1, 0, 1}. That is exactly the type of relation in clause 2.
- [arXiv 2405.11084](https://arxiv.org/pdf/2405.11084) discusses consequences of LI for rational shifts of ordinates.

I didn't find a paper that states this exact pair of corollaries, and none would be expected because they are trivial instances of the definition.

Searched: "linear independence hypothesis zeta zeros ordinates rational multiple of another consequence". Other results reviewed: [arXiv 2311.04860](https://arxiv.org/pdf/2311.04860), [arXiv 1912.04972](https://arxiv.org/pdf/1912.04972), [AMS abstract](https://www.ams.org/amsmtgs/2165_abstracts/1050-11-7.pdf).

Verdict: not worth keeping. It is a correct but decorative unpacking of the hypothesis, with no content beyond its definition.
