# The reality clause plus positivity makes every closed-universe overlap real and symmetric

- Hypothesis: #22 A closed universe has only one quantum state ([file](../../hypotheses/022-a-closed-universe-has-only-one-quantum-state.md), [Lean](../../formal/H022.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [022-the-reality-clause-plus-positivity-makes-every-closed-univer-try3.lean](022-the-reality-clause-plus-positivity-makes-every-closed-univer-try3.lean)

## Result
Take any two closed-universe preparations a and b. Their nonperturbative overlap G(a,b) is a real number, and it is symmetric: G(a,b) = G(b,a). So no transition amplitude in the closed universe carries a complex phase. Reversing the order of two preparations never changes their overlap.

## How it follows from the hypothesis
1. Apply positivity of the path integral to the two-element family (a, b). The 2×2 Gram matrix is Hermitian. So G(a,a) and G(b,b) have zero imaginary part, and G(b,a) is the complex conjugate of G(a,b): Re G(b,a) = Re G(a,b) and Im G(b,a) = -Im G(a,b).
2. Positivity also makes the 2×2 Gram determinant nonnegative in the complex order. Its real part is G(a,a)G(b,b) - (Re G(a,b))² - (Im G(a,b))², so this is ≥ 0. This is the Cauchy–Schwarz inequality.
3. Clause (iii) says the real Gram matrix of (a, b) has rank ≤ 1. A real 2×2 matrix with nonzero determinant is invertible and has rank 2. So the real determinant is zero: G(a,a)G(b,b) = (Re G(a,b))².
4. Subtract step 3 from step 2. This gives (Im G(a,b))² ≤ 0, so Im G(a,b) = 0.
5. Combine this with step 1: G(b,a) = conj G(a,b) = G(a,b).

Clause (iii) only says that the real span of the states is at most one-dimensional. That alone would still allow complex overlaps. Positivity of the inner product is what turns it into reality of every single amplitude. The argument does not use the complex rank bound (ii).

## Why the hypothesis is needed
In the `notAlways` world, state 0 is 1 and every other state is i. That world is positive semidefinite and has complex rank 1. But G(0,1) = 1·conj(i) = -i, which has imaginary part -1, and G(1,0) = i ≠ G(0,1). So positivity and one-dimensionality are not enough. The Result needs the reality clause.

```lean
/-- Every nonperturbative overlap between two closed-universe preparations is a real
  number and is symmetric under exchanging the two preparations. -/
def Result (w : World) : Prop :=
  ∀ a b : ℕ, (w.G a b).im = 0 ∧ w.G a b = w.G b a
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English summary says G(a,b) is real and G(a,b) = G(b,a) for all a, b. That is exactly what `Result` states. Phrases like "no transition amplitude carries a complex phase" just restate it and add nothing new.
- **Why FROM_WILD is NO.** The Result is the "real" part of the hypothesis stated another way. It is not a new consequence of that part.
  - Clause (iii) together with positivity just says every prepared state is a real multiple of one fixed vector. Overlaps of such states are automatically real and symmetric. So the Result is a special case of what the hypothesis already says.
  - Getting from (iii) to the Result needs only standard linear algebra. A PSD Hermitian 2×2 matrix whose realified Gram matrix has determinant zero must have Im G(a,b) = 0. That is Cauchy–Schwarz plus a rank count, with no physics involved.
  - The wild content of the hypothesis is that the space is one-dimensional, i.e. that a closed universe has no possibilities. The argument never uses that part: by the write-up's own account, clause (ii), the dimension bound, is never used. Clause (i) is not used either.
  - What is actually used is (iii), the realness assumption, which is the least surprising part. It is usually motivated by the gravitational path integral being real or CPT-invariant, and real overlaps are close to how "real Hilbert space" is defined in this setting.
  - The `notAlways` example only shows that (iii) can't be dropped. It does not make the step any deeper.
- **Novelty.** Harlow–Usatyuk–Zhao (arXiv 2501.02359, JHEP 02 (2026) 108) start from the premise that "the Hilbert space of quantum gravity in a closed universe is one-dimensional and real." In a real one-dimensional Hilbert space, inner products are real and symmetric by definition. The linear-algebra step is textbook material. I found nothing new.
- **Verdict:** not worth keeping. It's a reformulation of the realness clause plus Cauchy–Schwarz, with no physical content beyond the assumption itself.
- **Search:** "Harlow Usatyuk Zhao closed universe Hilbert space one-dimensional real 2501.02359". Sources: [arXiv 2501.02359v2](https://arxiv.org/html/2501.02359v2), [JHEP 02(2026)108](https://link.springer.com/article/10.1007/JHEP02(2026)108), [Quanta summary](https://www.quantamagazine.org/cosmic-paradox-reveals-the-awful-consequence-of-an-observer-free-universe-20251119/?id=1), [arXiv 2503.09681](https://arxiv.org/html/2503.09681v1)
