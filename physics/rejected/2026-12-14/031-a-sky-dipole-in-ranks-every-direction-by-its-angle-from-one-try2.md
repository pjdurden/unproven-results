# A sky dipole in α ranks every direction by its angle from one axis, with a single maximum direction and the minimum exactly opposite it

- Hypothesis: #31 Constants of nature vary across space ([file](../../hypotheses/031-constants-of-nature-vary-across-space.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [031-a-sky-dipole-in-ranks-every-direction-by-its-angle-from-one-try2.lean](031-a-sky-dipole-in-ranks-every-direction-by-its-angle-from-one-try2.lean)

## Result
Suppose the fine-structure constant really varies across the sky as a nonzero dipole. Then there is a single direction p on the celestial sphere with three properties:

1. **Ordering.** For any two directions m and m', α(m) < α(m') exactly when m is farther from p than m' is (that is, m·p < m'·p). How α ranks the sky depends only on angle from one axis. Directions at the same angle from p share the same α, and nothing else about a direction affects its α.
2. **Unique maximum.** Every direction other than p has strictly smaller α. The largest value is reached in exactly one direction.
3. **Unique minimum, exactly opposite.** Every direction other than −p has strictly larger α. The smallest value is reached in exactly one direction, the antipode of the maximum.

One consequence is that, in principle, the ranking of α values alone fixes a preferred axis in the sky. No direction-independent "true" value of α exists for a local observer to compare against.

## How it follows from the hypothesis
1. Write α(n) = α₀(1 + A n·d) with α₀ > 0, A ≠ 0 and d a unit vector. Split on the sign of A.
2. If A > 0, set p = d and c = α₀A > 0. If A < 0, set p = −d and c = −α₀A > 0, using n·(−d) = −(n·d). Either way, α(n) = α₀ + c (n·p) on unit directions, with c > 0 (lemma `ordered_of_affine`). The nonzero amplitude is used only here: it makes c strictly positive.
3. Since c > 0, n ↦ α₀ + c(n·p) is strictly increasing in n·p, so the ordering of α matches the ordering of n·p (property 1).
4. Strict Cauchy–Schwarz on the sphere: if m and p are distinct unit vectors, then m·p < 1. The reason is |m − p|² = 2 − 2 m·p. If m·p ≥ 1, this sum of three squares is ≤ 0, so every component of m − p is zero and m = p (lemma `dot_lt_one`).
5. Since p·p = 1, step 4 gives m·p < p·p for every m ≠ p, and step 3 turns this into α(m) < α(p) (property 2).
6. −p is a unit vector. For m ≠ −p, step 4 gives m·(−p) < 1, so m·p > −1 = (−p)·p, and step 3 gives α(−p) < α(m) (property 3).

## Why the hypothesis is needed
Take a world where α is the same in every direction (α = 1/137). For any unit p, the direction −p differs from p, because −p = p would force p = 0, which is not a unit vector. Property 2 would then require α(−p) < α(p), which is false when α is constant. So no world with a constant α satisfies the Result. A dipole with a nonzero amplitude is exactly what produces a strict, axis-aligned ordering with a unique maximum.

```lean
/-- The variation of α over the sky is ordered purely by angle from one axis `p`:
α is strictly larger the closer a direction is to `p`, it peaks only at `p`, and it
bottoms out only at the antipode `-p`. -/
def Result (w : World) : Prop :=
  ∃ p : Fin 3 → ℝ, IsUnit3 p ∧
    (∀ m m' : Fin 3 → ℝ, IsUnit3 m → IsUnit3 m' →
      (w.alpha m < w.alpha m' ↔ dot m p < dot m' p)) ∧
    (∀ m : Fin 3 → ℝ, IsUnit3 m → m ≠ p → w.alpha m < w.alpha p) ∧
    (∀ m : Fin 3 → ℝ, IsUnit3 m → m ≠ -p → w.alpha (-p) < w.alpha m)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH (No).** The three numbered properties do match the Lean `Result`. Two parts of the English go further than what the Lean shows:
  - "Directions at the same angle from p share the same α, and nothing else about a direction affects its α." This does follow from the iff, since neither direction is less than the other, so the values are equal. It is still stated as a separate physical claim when it is only a consequence of the ordering.
  - "No direction-independent 'true' value of α exists for a local observer to compare against." Nothing in `Result` says this. It is an interpretive claim about observers and metrology. The model has no observer and no notion of a "true" value. This is overclaiming, so the answer is NO.
- **FROM_WILD (No).** The Result is a well-known fact about any nonconstant affine function f(n) = a + c·(n·p) on the unit sphere: it is strictly monotone in n·p, has one maximum at p and one minimum at −p. The proof only uses three things: the dipole formula, the fact that A ≠ 0 (which makes c nonzero, and its sign gives p = ±d), and strict Cauchy–Schwarz on S². All of this is plain mathematics about the formula α₀(1 + A cos θ). It is the definition of a dipole restated. It says nothing about what is actually physically wild here: α varying, chemistry differing between regions, or the equivalence principle failing. Replace α with any dipole field, such as the CMB temperature dipole, and the theorem is the same. The `notAlways` and "why the hypothesis is needed" sections only show that a constant function has no strict maximum, which is trivial. Using the hypothesis is close to a restatement, not a consequence.
- **NOVELTY (Known).** Webb/King et al. fit Δα/α = A cos Θ + m, with Θ measured from the "direction of maximal increase." That makes it immediate that α peaks on the axis and is lowest at the antipode. The result is part of how the model is defined and appears in the papers' own setup (King et al. 2012, Berengut et al. 2010). Any textbook on dipoles or first-order spherical harmonics covers the maximum/minimum at the poles.
- **Verdict:** Not worth keeping. The result is a correctly formalised tautology about cos θ, and the English adds an interpretive claim that isn't proved.

Searches: "Webb King 2010 fine-structure constant spatial dipole direction maximum antipode"

Sources:
- [Webb et al. 2010, arXiv:1008.3907](https://arxiv.org/abs/1008.3907)
- [ar5iv version](https://ar5iv.labs.arxiv.org/html/1008.3907)
- [King et al. 2012, arXiv:1202.4758](https://arxiv.org/abs/1202.4758)
- [Berengut et al. 2010, arXiv:1009.0591](https://arxiv.org/pdf/1009.0591)
- [PRL 107, 191101](https://link.aps.org/doi/10.1103/PhysRevLett.107.191101)
