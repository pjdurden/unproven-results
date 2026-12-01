# A closed universe's path-integral overlaps are symmetric: ⟨a|b⟩ = ⟨b|a⟩

- Hypothesis: #22 A closed universe has only one quantum state ([file](../../hypotheses/022-a-closed-universe-has-only-one-quantum-state.md), [Lean](../../formal/H022.lean))
- Date: 2026-12-01
- Status: REJECTED
- Lean: [022-a-closed-universe-s-path-integral-overlaps-are-symmetric-a-b-try1.lean](022-a-closed-universe-s-path-integral-overlaps-are-symmetric-a-b-try1.lean)

## Result
Take any two closed-universe preparations a and b. Their nonperturbative overlap stays the same when the bra and the ket are swapped: G(a,b) = G(b,a). Equivalently, every transition amplitude between preparations is a real number. No overlap carries a complex interference phase, so no measurement on prepared states can detect a time-reversal-odd phase.

## How it follows from the hypothesis
1. For any pair (a, b), take the family `![a, b]`. Its complex Gram matrix is the 2×2 matrix [[G_aa, G_ab],[G_ba, G_bb]]. Its real Gram matrix holds the real parts of those entries.
2. A 2×2 matrix over a field with rank ≤ 1 has zero determinant. If the determinant were nonzero, the matrix would be invertible and would have rank 2. Part (ii) of the hypothesis then gives G_aa G_bb − G_ab G_ba = 0. Part (iii) gives Re G_aa Re G_bb − Re G_ab Re G_ba = 0.
3. The path-integral Gram matrix is positive semidefinite, so it is Hermitian. This gives G_ba = conj(G_ab), and it shows that G_aa is real (Im G_aa = 0).
4. Take the real part of the complex determinant identity and subtract the real determinant identity. Every term cancels except (Im G_ab)² = 0, so Im G_ab = 0.
5. So Re G_ba = Re G_ab, and Im G_ba = −Im G_ab = 0 = Im G_ab. Therefore G_ab = G_ba.

## Why the hypothesis is needed
The argument needs both one-dimensionality (ii) and reality (iii), together with Hermiticity. Neither part works alone. Take the world from `notAlways`. Its space is complex one-dimensional, and the second state is i times the first. There G(0,1) = −i and G(1,0) = i, so the overlap is not symmetric. The theorem `needs` uses that world as the counterexample to Result.

```lean
/-- The nonperturbative overlap of any two closed-universe preparations is
  symmetric under exchanging bra and ket (equivalently, it is real). -/
def Result (w : World) : Prop := ∀ a b : ℕ, w.G a b = w.G b a
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The Lean `Result` only says G(a,b) = G(b,a). The English says more than that:
  - **"Equivalently, every transition amplitude is real."** This is only equivalent because of Hermiticity, and Hermiticity comes from the modelling field `G_psd`, not from `Result`. That part is acceptable.
  - **"No measurement on prepared states can detect a time-reversal-odd phase."** This is an operational, physical claim. Nothing in the formal model has measurements or time reversal. Because the English goes past what was proved, MATCH is NO.
- **FROM_WILD.** `Result` restates clause (iii), the "real" part of the hypothesis. Clause (iii) says every prepared state is a real multiple of one state. Together with the Hermiticity that `G_psd` builds in, real overlaps follow at once. That means the overlaps are symmetric.
  - The 2×2 determinant argument only turns the "rank of Re G ≤ 1" encoding back into "the overlaps are real." The physics in it is no deeper than the word "real" in the hypothesis.
  - Clause (i), nonzero norm, is never used.
  - The wild part is one-dimensionality, and alone it cannot give the Result. `notAlways` shows this: it is one-dimensional but not real, and `Result` fails there. So the Result rests on the reality clause plus a modelling assumption, not on the "only one state" claim. This is a special case or restatement of the hypothesis, not a consequence of it.
- **NOVELTY.** The source paper already states that the nonperturbative closed-universe Hilbert space is "one-dimensional and real." Real overlaps (and so symmetric ones, given Hermiticity) are an immediate part of that claim. This also matches the standard fact that the gravitational path integral gives real amplitudes in time-reversal-invariant theories. Searched "Harlow Usatyuk Zhao closed universe one-dimensional Hilbert space real inner product overlaps." The hits restate "one-dimensional and real" and the rank-one Gram matrix. I found no separate walkthrough of the overlap calculation, but there is nothing new to find: the claim is a restatement.
- **Verdict.** Not worth keeping. It just relabels the "real" part of the hypothesis, and the English oversells it.

Sources:
- [arXiv:2501.02359 (HUZ)](https://arxiv.org/html/2501.02359v2)
- [JHEP 02(2026)108](https://link.springer.com/article/10.1007/JHEP02(2026)108)
- [alphaXiv overview](https://alphaxiv.org/overview/2501.02359v2)
- [arXiv:2503.09681](https://arxiv.org/html/2503.09681v1)
- [Quanta Magazine](https://www.quantamagazine.org/cosmic-paradox-reveals-the-awful-consequence-of-an-observer-free-universe-20251119/?id=1)
