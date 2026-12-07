# The cyclic triple overlap of any three closed-universe states equals the product of their norms

- Hypothesis: #22 A closed universe has only one quantum state ([file](../../hypotheses/022-a-closed-universe-has-only-one-quantum-state.md), [Lean](../../formal/H022.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [022-the-cyclic-triple-overlap-of-any-three-closed-universe-state-try2.lean](022-the-cyclic-triple-overlap-of-any-three-closed-universe-state-try2.lean)

## Result
Assume the hypothesis holds in a world, and take any three prepared closed-universe states a, b, c. Their cyclic triple overlap, the Bargmann invariant, satisfies

G(a,b) G(b,c) G(c,a) = G(a,a) G(b,b) G(c,c).

The argument of the Bargmann invariant is the Pancharatnam (geometric) phase picked up around the loop a → b → c → a. The result says the triple overlap of every loop of preparations equals the product of the three norms. Those norms are nonnegative because G is positive semidefinite, so the triple overlap is a nonnegative real number and no loop carries a nontrivial geometric phase. For states of positive norm, the modulus is as large as Cauchy-Schwarz allows.

Without the hypothesis this fails. A positive semidefinite inner product on preparations can give a loop with a negative triple overlap even when every norm is positive.

## How it follows from the hypothesis
1. **Off-diagonal minors vanish.** Take any four labels a, b, c, d and the 4×4 Gram matrix M of the family (a, b, c, d). Clause (ii) gives rank M ≤ 1.
2. **Pick out a 2×2 block.** The block with rows (a, b) and columns (c, d) is not a principal block. It equals S·M·T, where S and T are 0/1 selection matrices. Multiplying cannot raise rank, so this block also has rank ≤ 1.
3. **Its determinant is zero.** A 2×2 matrix with nonzero determinant is invertible and so has rank 2. Therefore G(a,c) G(b,d) = G(a,d) G(b,c) for all a, b, c, d. This step uses a minor whose rows and columns come from different states, which no argument using only pairs of states can reach.
4. **Two instances.** The labels (a, b, b, c) give G(a,b) G(b,c) = G(a,c) G(b,b). The labels (a, c, a, c) give G(a,a) G(c,c) = G(a,c) G(c,a).
5. **Combine them.** G(a,b) G(b,c) G(c,a) = G(b,b) · G(a,c) G(c,a) = G(a,a) G(b,b) G(c,c). In Lean this is `linear_combination G(c,a)·m₁ − G(b,b)·m₂`.

## Why the hypothesis is needed
Positivity of the gravitational inner product is not enough. Take three real vectors in three dimensions:

- v₀ = (1, 1, 0)
- v₁ = (0, 1, 1)
- v₂ = (1, 0, −1)

The kernel G(a,b) = ⟨vₐ, v_b⟩ is positive semidefinite. Paired with the Kronecker perturbative inner product, it gives a valid World. In that world:

- the loop's triple overlap is 1 · (−1) · 1 = −1;
- the product of the norms is 2 · 2 · 2 = 8.

So the loop through these three preparations carries geometric phase π. Only clause (ii), that the nonperturbative Hilbert space is one-dimensional, rules this out.

```lean
/-- The cyclic Bargmann invariant of any three prepared closed-universe states equals
  the product of their norms, so no loop of preparations carries a geometric phase. -/
def Result (w : World) : Prop :=
  ∀ a b c : ℕ, w.G a b * w.G b c * w.G c a = w.G a a * w.G b b * w.G c c
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English states the exact identity G(a,b)G(b,c)G(c,a) = G(a,a)G(b,b)G(c,c), so it matches Result. Two small problems in the wording:
  - The headline says "product of their norms", but G(a,a) is a squared norm.
  - The extra claims ("nonnegative real, no geometric phase", "modulus as large as Cauchy–Schwarz allows") follow directly once G is positive semidefinite. They are commentary, not extra content in Result.
- **FROM_WILD.** Result does use clause (ii), the one-dimensionality claim, which is the wild part of the hypothesis. But it is an immediate corollary of that claim, not a real consequence of it.
  - A positive semidefinite Gram matrix of rank ≤1 means G(a,b) = v_a·conj(v_b) for some complex numbers v_a. The identity then follows at once: both sides equal |v_a|²|v_b|²|v_c|².
  - Any rank-1 PSD matrix satisfies it, whatever the physics. The Lean proof (2×2 minors vanish, then combine two of them) is just the coordinate form of "rank 1 ⇒ G = vv*".
  - Clause (iii), "real", and the perturbative fields `pert`/`pert_indep` play no role.
  - "No geometric phase in a one-dimensional Hilbert space" is close to a restatement. A 1D projective Hilbert space is a single point, so it has no Pancharatnam phase.
  - The counterexample only shows that positivity alone is not enough. It does not show that the result says anything about quantum gravity.
- **NOVELTY.** I found nothing linking Harlow–Usatyuk–Zhao to Bargmann invariants. Still, the underlying fact is textbook:
  - Bargmann invariants of states that all lie on a single ray are trivially real and positive.
  - Rank-1 Gram matrices have vanishing 2×2 minors.
  - The HUZ paper itself frames its gravitational path integral argument as "the Gram matrix has rank one" and builds on that.
  - Calling it "not found" would mistake a missing phrasing for a new result.
- **Verdict.** This is a trivial corollary dressed up as a result. Not worth keeping.
- **Search:** "Harlow Usatyuk Zhao closed universe one-dimensional Hilbert space Bargmann invariant geometric phase".

Sources:
- [arXiv:2501.02359 (HUZ)](https://arxiv.org/pdf/2501.02359)
- [alphaxiv overview](https://alphaxiv.org/overview/2501.02359v2)
- [JHEP02(2026)108](https://link.springer.com/article/10.1007/JHEP02(2026)108)
- [Bargmann invariants & geometric phases, quant-ph/9907080](https://arxiv.org/pdf/quant-ph/9907080)
- [Quanta article](https://www.quantamagazine.org/cosmic-paradox-reveals-the-awful-consequence-of-an-observer-free-universe-20251119/)
