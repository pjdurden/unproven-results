# Closed-universe overlaps are real and saturate Cauchy–Schwarz: ⟨a|b⟩² = ⟨a|a⟩⟨b|b⟩

- Hypothesis: #22 A closed universe has only one quantum state ([file](../../hypotheses/022-a-closed-universe-has-only-one-quantum-state.md), [Lean](../../formal/H022.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [022-closed-universe-overlaps-are-real-and-saturate-cauchy-schwar-try3.lean](022-closed-universe-overlaps-are-real-and-saturate-cauchy-schwar-try3.lean)

## Result

Take any two closed-universe preparations a and b. Their nonperturbative overlap satisfies the exact complex identity

  G(a,b)² = G(a,a) · G(b,b).

The right-hand side is a real nonnegative number, because the diagonal of a PSD Hermitian form is real and nonnegative. So the identity says two things at once:

1. **Every transition amplitude is real.** If z² is real and nonnegative, then z is real. The path integral leaves no room for relative phases between preparations, so nothing like a Berry or Aharonov–Bohm phase can appear between them.
2. **Cauchy–Schwarz is saturated.** For any two preparations with nonzero norm, the normalized overlap is exactly +1 or −1. The transition probability is 1, so any two such preparations are perfectly correlated or perfectly anticorrelated.

Perturbative QFT on the background gives infinitely many independent states. Nonperturbatively, no two states can interfere with a nontrivial phase.

## How it follows from the hypothesis

1. **A rank bound forces a zero determinant.** A 2×2 matrix over a field with rank ≤ 1 has determinant 0. If the determinant were nonzero, the matrix would be a unit and its rank would be 2. This is `det_zero_of_rank_le_one`.
2. **The complex clause gives one equation.** Apply clause (ii) to the family (a,b). The complex Gram determinant vanishes: G(a,a)G(b,b) − G(a,b)G(b,a) = 0.
3. **The real clause gives a second equation.** Apply clause (iii) to the same family. The real Gram determinant vanishes: Re G(a,a)·Re G(b,b) − Re G(a,b)·Re G(b,a) = 0.
4. **Hermiticity relates the entries.** Positive semidefiniteness of the path-integral inner product makes the 2×2 Gram matrix Hermitian. So G(b,a) = conj G(a,b), and G(a,a) and G(b,b) have zero imaginary part.
5. **Combine the two equations.** Write z = G(a,b). Taking the real part of step 2 gives Re G(a,a)·Re G(b,b) = (Re z)² + (Im z)². Step 3 gives Re G(a,a)·Re G(b,b) = (Re z)². Subtracting, (Im z)² = 0, so Im z = 0.
6. **Conclude.** With Im z = 0 and the diagonal entries real, compare real and imaginary parts of z² and G(a,a)G(b,b). They agree, which gives the identity.

## Why the hypothesis is needed

The Result fails in a world built from two orthogonal preparations. That world has rank-2 Gram matrices: overlap 0 and both norms 1, so 0² ≠ 1·1. This is `needs`.

Both rank clauses do real work in the proof:
- **Complex dimension 1 alone is not enough.** In the frozen `notAlways` world, the overlap between the two states is −i. Its square is −1, but the product of the norms is 1.
- **The realness clause alone is not enough.** It controls only Re G. The complex determinant is what bounds |G(a,b)|², and the two equations have to be combined to remove the imaginary part.

```lean
/-- Closed-universe overlaps are real and saturate Cauchy–Schwarz:
  for any two preparations, ⟨a|b⟩² = ⟨a|a⟩⟨b|b⟩ exactly, as complex numbers. -/
def Result (w : World) : Prop :=
  ∀ a b : ℕ, (w.G a b) ^ 2 = w.G a a * w.G b b
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**1. MATCH: NO.** The headline English line is a fair reading of `Result`. With `G_psd` in place, z² = G(a,a)G(b,b) ≥ 0 does force z to be real. The problem is the extra physics in the prose, which `Result` does not state:
- "No Berry or Aharonov–Bohm phase can appear." The Lean model has no parameters, no paths and no holonomy, so it says nothing about either.
- "Transition probability is 1" and "perfectly correlated or anticorrelated." This is interpretation layered on a normalized Gram entry of ±1.
- "Perturbative QFT gives infinitely many independent states." This comes from the `pert_indep` field, which `Result` never uses.

Small point: the English says the result holds "for any two preparations with nonzero norm," but `Result` also covers norm-zero states (trivially). Since I'm unsure about the overclaims, the answer is NO.

**2. FROM_WILD: NO.** `Result` is the hypothesis restated for k = 2. If the complex Gram rank is ≤ 1 and the realified Gram rank is ≤ 1, then every 2×2 Gram determinant vanishes. Add the Hermiticity that PSD already gives you and the identity follows. This is undergraduate linear algebra applied to one pair (a, b) of the hypothesis's own clauses (ii) and (iii).

Saying "the Hilbert space is one-dimensional and real" already means every state is a real multiple of one vector ψ. Then ⟨a|b⟩ = λ_a λ_b ‖ψ‖², so the identity is immediate. Nothing in the proof touches what makes the hypothesis wild: wormholes, the gravitational path integral, or observers. Clause (i) is never used either. The `needs` counterexample (two orthogonal states) only shows that a rank bound is needed, which is obvious.

**3. NOVELTY: KNOWN.** Harlow–Usatyuk–Zhao state directly that the closed-universe Hilbert space is "one-dimensional and real." That is exactly the input here, and real, Cauchy–Schwarz-saturating overlaps are just what that statement means written out. Their argument is reported to work through the rank of the Gram matrix: a summary says the replica-wormhole computation gives a rank-one Gram matrix on average. It also gets the real structure from CRT acting as a gauge symmetry. I found nothing presenting this identity as a separate result, because it isn't one.

Searches: one query, "Harlow Usatyuk Zhao closed universe one-dimensional Hilbert space overlaps real inner product." Only abstracts and snippets came back; I did not read the full paper text.
- https://arxiv.org/abs/2501.02359 and https://arxiv.org/html/2501.02359v2
- https://link.springer.com/article/10.1007/JHEP02(2026)108
- https://www.quantamagazine.org/cosmic-paradox-reveals-the-awful-consequence-of-an-observer-free-universe-20251119/
- https://arxiv.org/html/2503.09681v1 (follow-up on observers in holographic maps)

Verdict: don't keep it. It is a tautological corollary dressed up in physics language.
