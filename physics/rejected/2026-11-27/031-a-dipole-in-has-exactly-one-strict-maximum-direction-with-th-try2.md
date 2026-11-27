# A dipole in α has exactly one strict maximum direction, with the strict minimum at its antipode

- Hypothesis: #31 Constants of nature vary across space ([file](../../hypotheses/031-constants-of-nature-vary-across-space.md), [Lean](../../formal/H031.lean))
- Date: 2026-11-27
- Status: REJECTED
- Lean: [031-a-dipole-in-has-exactly-one-strict-maximum-direction-with-th-try2.lean](031-a-dipole-in-has-exactly-one-strict-maximum-direction-with-th-try2.lean)

## Result
Suppose the fine-structure constant inferred along a line of sight follows a true dipole. Then there is exactly one direction p on the celestial sphere where α is largest: every other direction gives a strictly smaller value. There is also exactly one direction where α is smallest, and it is the antipode −p: every other direction gives a strictly larger value.

So the hypothesis says more than "α is not the same everywhere". It gives the sky a single oriented axis. No other direction can tie the maximum or the minimum, so no ring or patch of directions shares an extreme value. If a survey found two different directions that both gave the highest α, a pure dipole would be ruled out.

## How it follows from the hypothesis
1. **Unit vectors and their antipodes.** If d is a unit vector, then −d is one too. Also n·(−d) = −(n·d) and (−n)·d = −(n·d). Lemmas: `unit_neg`, `dot_neg_right`, `dot_neg_left`.
2. **Key geometric lemma (`dot_lt_one`).** Let n ≠ d be unit vectors. Then n·d < 1. To see this, suppose n·d ≥ 1. Then |n − d|² = 2 − 2 n·d ≤ 0. Each squared component (nᵢ − dᵢ)² must then be 0, so n = d, which contradicts n ≠ d.
3. **Unpack the hypothesis.** It gives α₀ > 0, A ≠ 0 and a unit axis d with α(n) = α₀(1 + A n·d). Split on the sign of A.
4. **Case A > 0, take p = d.**
   - For n ≠ d, step 2 gives n·d < 1, so α(d) − α(n) = α₀A(1 − n·d) > 0.
   - For n ≠ −d, step 2 applied to −d gives n·d > −1, so α(n) − α(−d) = α₀A(1 + n·d) > 0.
5. **Case A < 0, take p = −d.** The same two inequalities hold, using the positive factor α₀(−A).
6. **Conclusion.** In both cases p is the only direction with the strict maximum, and −p is the only direction with the strict minimum.

## Why the hypothesis is needed
Take a world where α equals 1/137 in every direction. It satisfies every structural axiom of `World`, but the Result fails there. Whatever direction p is proposed, its antipode −p is a different unit vector: if −p = p, every component would be 0, and p would not be a unit vector. Yet α(−p) = α(p), so the required strict inequality α(−p) < α(p) is false. In an isotropic universe every direction ties for the maximum. The single preferred axis comes only from the nonzero dipole.

```lean
/-- The sky has a single direction `p` where the line-of-sight fine-structure constant
is strictly largest, and its antipode `-p` is the single direction where it is
strictly smallest. -/
def Result (w : World) : Prop :=
  ∃ p : Fin 3 → ℝ, IsUnit3 p ∧ ∀ n : Fin 3 → ℝ, IsUnit3 n →
    (n ≠ p → w.alpha n < w.alpha p) ∧ (n ≠ -p → w.alpha (-p) < w.alpha n)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** Result says there is a unit p where α(n) < α(p) for every other unit n, and α(−p) < α(n) for every n ≠ −p. That is exactly a unique strict maximum at p and a unique strict minimum at −p, which is what the English claims. The extra English remarks ("no ring or patch ties", "two maximal directions would rule out a pure dipole") follow directly from that statement and add nothing new. The English mentions a sign split on A; the Result covers both signs through the choice of p, so this is consistent.
- **From the wild part: no.** The Result is a basic fact about the dipole form, not about α varying in nature. Any function a + b·(n·d) with b ≠ 0, restricted to the unit sphere, has a unique maximum at ±d and a unique minimum at the opposite point. This is Cauchy–Schwarz with its equality case: n·d < 1 when n ≠ d. The physics adds nothing. `c`, `hbar`, `eps0` and `charge` are never used. The equivalence principle and "chemistry differs" play no role. The hypothesis is used only as the formula α₀(1 + A cos θ), so the Result is a textbook property of cos θ under another name. The `notAlways` counterexample (constant α) only shows that A ≠ 0 is needed, and that is just the definition of a non-trivial dipole. Nothing here could be tested against Webb et al. beyond what "dipole" already means. In particular, the survey test "two maximal directions would rule out a pure dipole" is empty in practice: observers fit a dipole model and never measure exact ties.
- **Novelty: known.** That cos ψ peaks at ψ = 0 and bottoms out at ψ = π is standard. Webb et al. and King et al. parameterize the effect as Δα/α ∝ cos ψ about an axis near RA ≈ 17.3h, Dec ≈ −61°, and in that model the maximum lies along the axis and the minimum at its antipode. My search found no source that spells out "unique max, antipodal min", but that is because the fact is too elementary to state, not because it is new.
- **Verdict: do not keep.** It is correct but trivial: the Result is just what "dipole" means, not a consequence of the wild claim.

Searches: "Webb King 2010 fine-structure constant spatial dipole direction maximum antipode alpha cos theta".
Sources:
- [Webb et al. 2010, arXiv:1008.3907](https://arxiv.org/pdf/1008.3907)
- [ar5iv 1008.3907](https://ar5iv.labs.arxiv.org/html/1008.3907)
- [arXiv:1009.0591](https://arxiv.org/pdf/1009.0591)
- [ar5iv 1008.3957](https://ar5iv.labs.arxiv.org/html/1008.3957)
- [King et al. 2012, arXiv:1202.4758](https://arxiv.org/pdf/1202.4758v1.pdf)
- [Cosmology Intertwined review, arXiv:2203.06142](https://arxiv.org/pdf/2203.06142)
- [α review, arXiv:2506.18328](https://arxiv.org/pdf/2506.18328)
