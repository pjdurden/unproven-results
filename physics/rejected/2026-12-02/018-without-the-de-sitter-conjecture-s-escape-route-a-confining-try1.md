# Without the de Sitter conjecture's escape route, a confining potential must reach V ≤ 0 somewhere, and a world with no scalar fields cannot expand

- Hypothesis: #18 Stable dark energy is forbidden ([file](../../hypotheses/018-stable-dark-energy-is-forbidden.md), [Lean](../../formal/H018.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [018-without-the-de-sitter-conjecture-s-escape-route-a-confining-try1.lean](018-without-the-de-sitter-conjecture-s-escape-route-a-confining-try1.lean)

## Result
Take any EFT of quantum gravity that has no metastable de Sitter vacuum. Then two things hold:

1. **Confining potentials reach V ≤ 0.** Suppose the scalar potential is confining, meaning V(φ) → +∞ as |φ| → ∞ in field space. Then some point of field space has vacuum energy V ≤ 0. So a potential that is positive everywhere and walls the fields in is impossible. It must dip into a Minkowski or anti-de Sitter region somewhere.
2. **No scalar fields means no expansion.** Suppose the theory has no scalar fields at all, so the only vacuum energy is a constant cosmological constant. Then the Hubble rate is exactly zero at all times. The universe cannot expand: Λ must be ≤ 0, and the Friedmann constraint then forces Λ = 0 and a static Minkowski background.

## How it follows from the hypothesis
1. Part 1: V is C², so it is continuous. Field space ℝⁿ is a proper metric space, so a continuous function that tends to +∞ at infinity attains a global minimum at some point p.
2. A global minimum is in particular a local minimum.
3. Suppose V > 0 everywhere. Then p is a local minimum with V(p) > 0, which is a metastable de Sitter vacuum. The hypothesis forbids this, so some point has V ≤ 0.
4. Part 2: if n = 0, field space has exactly one point p, because all maps from an empty index set are equal. That point is trivially a local minimum of V. The hypothesis then gives V(p) ≤ 0.
5. With no fields, the kinetic sum in the Friedmann constraint is empty and equals 0. Since φ(t) = p, the constraint reads 3 Mpl² H(t)² = V(p) ≤ 0.
6. Mpl > 0 and H² ≥ 0, so H(t)² = 0, which gives H(t) = 0 for every t.

## Why the hypothesis is needed
Consider the World with no fields, V ≡ 3, Mpl = 1 and H ≡ 1. It satisfies the Friedmann constraint, since 3·1·1 = 0 + 3, and it is an eternally expanding de Sitter universe. Its unique point is a local minimum with V = 3 > 0, so it violates the hypothesis. It also violates the Result, because H(0) = 1 ≠ 0.

```lean
/-- The potential is confining: it grows without bound at large field values. -/
def Confining (w : World) : Prop :=
  Filter.Tendsto w.V (Filter.cocompact (Fin w.n → ℝ)) Filter.atTop

/-- A confining potential must reach non-positive vacuum energy somewhere, and a world with
no scalar fields has vanishing Hubble rate at all times. -/
def Result (w : World) : Prop :=
  (Confining w → ∃ p : Fin w.n → ℝ, w.V p ≤ 0) ∧ (w.n = 0 → ∀ t, w.H t = 0)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English says more than `Result` does. `Result` only says two things: a confining potential has some point with V ≤ 0, and when n = 0 we get H ≡ 0. The English adds that "Λ must be ≤ 0… forces Λ = 0 and a static Minkowski background." It also says the potential "must dip into a Minkowski or anti-de Sitter region," which reads as a statement about vacua. `Result` claims neither. These extras do follow from the Friedmann field plus the hypothesis, but they aren't in `Result`. The title "a world with no scalar fields cannot expand" is a fair label for part 2. The "Take any EFT of quantum gravity" wording also suggests a physics result, when what was checked is a statement about this toy structure.
- **FROM_WILD:** Both parts are trivial uses of the hypothesis.
  - **Part 1:** A continuous coercive function on ℝⁿ has a global minimum, which is standard math. A global minimum is a local minimum, so the hypothesis says V(p) ≤ 0 there. This is just the contrapositive of the hypothesis applied to one point.
  - **Part 2:** With n = 0, field space is a single point, which is trivially a local minimum. The hypothesis then gives V ≤ 0. The Friedmann constraint `3Mpl²H² = V` then forces H = 0. So part 2 is "no Λ > 0" in the zero-field case, plugged into an equation that the `World` structure already assumes.
  - Neither part uses anything from the conjecture beyond its literal wording. The physics in the original paper is the gradient bound |∇V| ≥ c·V. The Lean hypothesis doesn't even encode it, only the weaker "no positive local minimum."
- **NOVELTY:** It's standard in the swampland literature that the de Sitter conjecture rules out a pure positive cosmological constant and stable positive minima, which pushes dark energy toward quintessence or rolling fields. Search: "swampland de Sitter conjecture rules out positive cosmological constant; potential with positive minimum forbidden; dark energy quintessence". Relevant hits:
  - [arXiv:1810.06532](https://arxiv.org/pdf/1810.06532) lists stable dS points as excluded and concludes that dark energy is quintessence, not Λ.
  - [arXiv:1811.00554](https://arxiv.org/pdf/1811.00554), [JHEP06(2019)103](https://link.springer.com/10.1007/JHEP06(2019)103): the refined conjecture.
  - [arXiv:2101.02942](https://pdf.arxiv.org/pdf/2101.02942)
  - [arXiv:1902.11014](https://arxiv.org/pdf/1902.11014)
  - [arXiv:2008.05465](https://arxiv.org/pdf/2008.05465)
  - The hypothesis's own source: [arXiv:1806.08362](https://arxiv.org/abs/1806.08362)

  "A confining potential must reach V ≤ 0 somewhere" is just the extreme value theorem applied to "no positive minimum," so it isn't a new result.
- **Verdict:** Don't keep it. It's a restatement or special case of the hypothesis dressed up with the extreme value theorem and the zero-field case.
