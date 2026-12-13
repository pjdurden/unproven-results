# Zeta zeros are not rational dilates of one another

- Hypothesis: #5 Linear independence of zeta zeros ([file](../../hypotheses/005-linear-independence-of-zeta-zeros.md), [Lean](../../formal/H005.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [005-zeta-zeros-are-not-rational-dilates-of-one-another-try2.lean](005-zeta-zeros-are-not-rational-dilates-of-one-another-try2.lean)

## Result
Let s be a zero of the Riemann zeta function with Re s > 0 and Im s > 0, and let q be a positive rational number with q ≠ 1. Then ζ(q·s) ≠ 0. So no nontrivial zero in the upper half plane maps to another zero when multiplied by a rational factor. For example, ζ(ρ) and ζ(2ρ) never both vanish, and ζ(ρ) and ζ(3ρ/2) never both vanish.

No unconditional proof of this is known. It does not follow from linear independence alone. The hypothesis only rules out rational relations between imaginary parts. To turn that into a statement about the zeros as complex numbers, the argument also uses Mathlib's theorem that ζ has no zeros on the half plane Re s ≥ 1. That theorem puts both points in the critical strip, so both imaginary parts are ordinates.

## How it follows from the hypothesis
1. Mathlib's non-vanishing theorem says ζ(z) ≠ 0 whenever Re z ≥ 1. So every zero z has Re z < 1.
2. Let γ = Im s. Then Re s > 0, and Re s < 1 by step 1, so γ is a positive ordinate of a nontrivial zero.
3. Suppose ζ(q s) = 0. Then Re(q s) = q·Re s > 0 and Im(q s) = qγ > 0. Step 1 gives Re(q s) < 1. So qγ is also in the ordinate set.
4. γ > 0 and q ≠ 1, so γ and qγ are distinct ordinates.
5. Now q·γ + (−1)·(qγ) = 0 is a ℚ-linear relation between two distinct members of the set, and the coefficient −1 is not zero. Linear independence forbids this (applied in the `linearIndependent_iff'` form to the two-element set). This contradiction shows ζ(q s) ≠ 0.

## Why the hypothesis is needed
Without the hypothesis, nothing stops a zero ρ = β + iγ in the strip from having a partner zero qρ = qβ + iqγ, provided qβ < 1. Ruling this out needs control over where the zeros sit or over how their ordinates relate arithmetically, and no such control is currently proved. The Riemann Hypothesis would also give the result, since it forces qβ = β = 1/2, which is impossible for q ≠ 1. The proof here uses neither RH nor any known fact about zero locations beyond the zero-free half plane Re s ≥ 1. What rules out the partner zero is ℚ-independence of the ordinates together with that zero-free half plane.

```lean
/-- No zero of zeta in the upper half of the right half plane is carried to another
zero by a rational dilation `s ↦ q s` with `q > 0`, `q ≠ 1`. -/
def Result : Prop :=
  ∀ s : ℂ, 0 < s.re → 0 < s.im → riemannZeta s = 0 →
    ∀ q : ℚ, 0 < q → q ≠ 1 → riemannZeta ((q : ℂ) * s) ≠ 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH.** The English statement matches Result exactly: take s with Re s > 0, Im s > 0 and ζ(s) = 0, and a rational q > 0 with q ≠ 1; then ζ(qs) ≠ 0. The extra remarks ("no unconditional proof known", "RH would also give it") are commentary and add nothing to the claim.
- **FROM_WILD = NO.** The proof uses linear independence only on a two-element subfamily: it needs γ and qγ never to be both ordinates. That means "no two zero ordinates have a rational ratio", which is a very weak special case of LI and not where the hypothesis gets its strength. LI is about relations among many ordinates (Ingham's oscillation of M(x)/√x needs all finite relations). Result is even weaker than "ordinate ratios are irrational", because the dilated zero must also have its real part scaled by the same factor, qβ. The only other input is Mathlib's zero-free half-plane Re s ≥ 1, which just confirms the two points are ordinates. Result is not proved unconditionally, but it also follows trivially from RH (qβ = 1/2 = β forces q = 1). So it is a corollary that sits strictly below two standard conjectures. This is the "instantiated / special case" pattern, so the answer is NO.
- **Value.** Low. It is a two-line consequence of a pairwise case of LI, and it gives no new insight into zeta zeros.
- **NOVELTY.** I found no paper that states ζ(ρ) = 0 ⇒ ζ(qρ) ≠ 0 as a result. The pairwise case ("no rational ratio between ordinates") is a well-known immediate consequence of LI. It is the k=2 case of the integer relations Ingham studied, and Best–Trudgian checked numerically that no small relations exist among the first ordinates. So the statement is folklore-level even though no source states it explicitly.
- Searched: "zeta zeros rational dilation ζ(ρ)=0 ζ(2ρ)=0 linear independence ordinates rational ratio". Results:
  - [Linear relations of zeroes of the zeta-function (arXiv 1209.3843)](https://ar5iv.labs.arxiv.org/html/1209.3843)
  - [Shifting the ordinates of zeros of ζ (arXiv 2405.11084)](https://arxiv.org/pdf/2405.11084)
  - [Martin, Toronto slides](https://personal.math.ubc.ca/~gerg/slides/Toronto-7Oct11.pdf)
  - [Kowalski, large sieve II: independence of zeros (arXiv 0807.2118)](https://arxiv.org/pdf/0807.2118)
  - [Inclusive prime number races (arXiv 1710.00088)](https://arxiv.org/pdf/1710.00088)
