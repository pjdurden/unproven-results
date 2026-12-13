# All nonperturbative closed-universe overlaps are real and saturate Cauchy-Schwarz

- Hypothesis: #22 A closed universe has only one quantum state ([file](../../hypotheses/022-a-closed-universe-has-only-one-quantum-state.md), [Lean](../../formal/H022.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [022-all-nonperturbative-closed-universe-overlaps-are-real-and-sa-try1.lean](022-all-nonperturbative-closed-universe-overlaps-are-real-and-sa-try1.lean)

## Result
Take any two closed-universe preparations a and b. Their nonperturbative inner product G(a,b) has zero imaginary part, so it is a real number. It also saturates the Cauchy-Schwarz inequality: |G(a,b)|² = G(a,a)·G(b,b). So every transition amplitude between prepared states carries no relative phase. Any two preparations are as correlated as two states can be, and the only freedom left is a sign.

## How it follows from the hypothesis
1. Any 2×2 matrix over a field with rank at most 1 has determinant 0. If the determinant were nonzero, the matrix would be invertible and so have rank 2 (`det_zero_of_rank_le_one`).
2. Apply this to the complex Gram matrix of the pair (a,b), using clause (ii) of the hypothesis. This gives G(a,a)G(b,b) − G(a,b)G(b,a) = 0.
3. Apply it to the real Gram matrix, using clause (iii). This gives Re G(a,a)·Re G(b,b) − Re G(a,b)·Re G(b,a) = 0.
4. The path integral gives a positive semidefinite, hence Hermitian, Gram matrix. So star G(b,a) = G(a,b), which means Re G(b,a) = Re G(a,b) and Im G(b,a) = −Im G(a,b). The diagonal entry G(a,a) is also real.
5. Take the real part of the complex determinant identity and substitute step 4. This gives Re G(a,a)Re G(b,b) − (Re G(a,b))² − (Im G(a,b))² = 0. Subtracting the real-Gram identity leaves (Im G(a,b))² = 0, so Im G(a,b) = 0.
6. Then |G(a,b)|² = (Re G(a,b))² = Re G(a,a)·Re G(b,b), by the real-Gram identity.

## Why the hypothesis is needed
Some worlds have positive semidefinite path-integral overlaps that are not real. One example is the world from the frozen `notAlways` construction. There, state 0 has feature 1 and every other state has feature i, so G(0,1) = 1·conj(i) = −i, whose imaginary part is −1. In that world the Result fails. A Hermitian, positive semidefinite inner product therefore does not force real amplitudes by itself. Reality comes from the wild claim that the space is one-dimensional over ℂ and also real.

```lean
/-- Every nonperturbative overlap of closed-universe preparations is real, and every
  pair of preparations saturates the Cauchy-Schwarz inequality. -/
def Result (w : World) : Prop :=
  ∀ a b : ℕ, (w.G a b).im = 0 ∧
    Complex.normSq (w.G a b) = (w.G a a).re * (w.G b b).re
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches `Result` closely. It says Im G(a,b) = 0 and |G(a,b)|² = G(a,a)·G(b,b), which equals Re G(a,a)·Re G(b,b) because the diagonal entries of a PSD Hermitian matrix are real. The line "the only freedom left is a sign" is commentary, but it does follow from a real value that saturates Cauchy-Schwarz. Nothing material is overclaimed.
- **From wild: NO.** `Result` is just clauses (ii) and (iii) of the hypothesis restricted to k = 2 and written out entry by entry.
  - A 2×2 Gram matrix has rank ≤ 1 exactly when its determinant is 0, which is Cauchy-Schwarz saturation.
  - The real Gram matrix having rank ≤ 1 adds (Re G(a,b))² = G(a,a)G(b,b). Combined with Hermiticity, that forces Im G(a,b) = 0.
  - Both steps are standard linear algebra applied to a special case of the hypothesis. Clause (iii) defines "real" as Re-Gram rank ≤ 1, so "overlaps are real" is the definition restated pairwise rather than a consequence.
  - The `notAlways` counterexample only shows that clause (iii) is independent of PSD. That is a fact about the modelling choice, not physics.
  - The reverse direction (Result ⇒ clauses ii and iii) is also essentially immediate. The theorem is close to an equivalent rephrasing.
- **Novelty: KNOWN.** In a one-dimensional real Hilbert space every state is a real multiple of one vector. So all overlaps are real and saturate Cauchy-Schwarz. This is the textbook meaning of the Harlow–Usatyuk–Zhao (HUZ) claim. HUZ (arXiv:2501.02359, published in JHEP in Feb 2026) explicitly describe the Hilbert space as "one-dimensional and real". Follow-up work attributes the real structure to the reflection operator being a gauge symmetry, and summaries describe the Gram matrix of prepared states as rank one.
- **Verdict:** Not worth keeping. It is a definitional unpacking of the hypothesis and adds no new physical content.
- **Search:** "Harlow Usatyuk Zhao closed universe one-dimensional Hilbert space real inner product overlaps"
  - [arXiv 2501.02359v2](https://arxiv.org/html/2501.02359v2)
  - [JHEP 02(2026)108](https://link.springer.com/article/10.1007/JHEP02(2026)108)
  - [alphaxiv overview](https://alphaxiv.org/overview/2501.02359v2)
  - [arXiv 2503.09681](https://arxiv.org/html/2503.09681v1)
  - [Quanta Magazine](https://www.quantamagazine.org/cosmic-paradox-reveals-the-awful-consequence-of-an-observer-free-universe-20251119/)
