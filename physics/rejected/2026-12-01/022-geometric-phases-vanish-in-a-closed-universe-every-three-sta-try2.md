# Geometric phases vanish in a closed universe: every three-state Bargmann invariant equals the product of norms

- Hypothesis: #22 A closed universe has only one quantum state ([file](../../hypotheses/022-a-closed-universe-has-only-one-quantum-state.md), [Lean](../../formal/H022.lean))
- Date: 2026-12-01
- Status: REJECTED
- Lean: [022-geometric-phases-vanish-in-a-closed-universe-every-three-sta-try2.lean](022-geometric-phases-vanish-in-a-closed-universe-every-three-sta-try2.lean)

## Result
Take any three closed-universe preparations a, b, c. Their nonperturbative overlaps satisfy

G(a,b) · G(b,c) · G(c,a) = G(a,a) · G(b,b) · G(c,c).

The left side is the Bargmann invariant of the triangle a → b → c → a. Its phase is the Pancharatnam geometric phase around that loop. When the three norms are nonzero, the identity says the normalized Bargmann invariant is exactly 1. So the geometric phase around every triangle of preparations is zero. With a = c the identity reduces to saturation of the Cauchy–Schwarz bound, |G(a,b)|² = G(a,a)G(b,b).

The identity does not need the "real" clause. Clause (iii) is never used. In the complex one-dimensional world of `notAlways`, the phases i and -i cancel around every loop, so the identity holds even though the hypothesis fails there. The result comes from clause (ii), the "only one state" clause.

## How it follows from the hypothesis
1. **Rank at most 1 forces determinants to vanish** (`det_zero_of_rank`). If a k×k matrix with k ≥ 2 had a nonzero determinant, it would be invertible. Its rank would then be k ≥ 2, which contradicts rank ≤ 1.
2. **Pairwise vanishing.** Apply step 1 to the Gram matrix of the 2-family (u, v), using clause (ii) for k = 2. This gives G(u,u)G(v,v) = G(u,v)G(v,u) for every pair. Use it for the pairs (a,b), (b,c) and (c,a).
3. **Three-state vanishing.** Apply step 1 to the 3-family (a, b, c), using clause (ii) for k = 3. Expanding the 3×3 determinant gives one more polynomial identity among the nine overlaps.
4. **Pure algebra** (`alg`). Set P = G(a,b)G(b,c)G(c,a), Q = G(b,a)G(c,b)G(a,c) and N = G(a,a)G(b,b)G(c,c).
   - Substituting step 2 into step 3 gives P + Q = 2N.
   - Multiplying the three identities of step 2 gives PQ = N².
   - So (P − N)² = P(P + Q − 2N) − (PQ − N²) = 0, which forces P = N.

   This step uses neither Hermiticity nor positivity, only the rank condition.

## Why the hypothesis is needed
In a world where preparations 0 and 1 are orthogonal unit states (two features, v₀ = (1,0) and all other v_a = (0,1)), the inner product is positive semidefinite and the perturbative axioms hold. Take the loop (0, 1, 0). The left side is G(0,1)G(1,0)G(0,0) = 0, but the right side is G(0,0)G(1,1)G(0,0) = 1. A two-dimensional space of states already breaks the identity. Only the collapse to one dimension makes it hold.

```lean
/-- The nonperturbative Bargmann invariant of every triangle of closed-universe
  preparations equals the product of their norms: the geometric phase around any
  loop of three preparations vanishes. -/
def Result (w : World) : Prop :=
  ∀ a b c : ℕ, w.G a b * w.G b c * w.G c a = w.G a a * w.G b b * w.G c c
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN

NOTES:
- **Match.** The headline English claim says G(a,b)G(b,c)G(c,a) = G(a,a)G(b,b)G(c,c) for all a, b, c, and that the geometric phase vanishes when the norms are nonzero. That is exactly `Result`. One aside is slightly overstated. The English says that with a = c the identity "reduces to" |G(a,b)|² = G(a,a)G(b,b). That only follows when G(a,a) ≠ 0, because otherwise you can't divide it out. The main claim is unaffected.

- **From the wild part.** No. The result is a textbook fact about Gram matrices of rank ≤ 1, renamed as physics:
  - A PSD Hermitian Gram matrix of rank ≤ 1 means G(a,b) = v_a·conj(v_b) with all v_a scalars.
  - So G(a,b)G(b,c)G(c,a) = |v_a|²|v_b|²|v_c|², which is the product of the norms.
  - Equivalently, the projective space of a 1-dimensional Hilbert space is a single point. Every Bargmann invariant is then trivially real and nonnegative, and every Pancharatnam phase is zero.
  - The submission's own notes show this. Only clause (ii), "dimension ≤ 1", is used. The physical part of Harlow–Usatyuk–Zhao (wormhole contributions to the gravitational path integral, the observer-relative picture) plays no role. Clause (iii), "real", isn't used either.
  - In effect the hypothesis is applied as the instantiation "the space is 1-dimensional". The result is that fact restated in the language of Bargmann invariants and adds no physics.
  - The (P−N)² = 0 algebra is a nice touch: it avoids using positivity. But it is still elementary linear algebra.
  - The counterexample showing the hypothesis is "needed" only shows that dimension 2 allows nontrivial loops, which is also standard.

- **Novelty.** The fact that a one-dimensional space (a single ray) has no geometric phase is standard background in the geometric-phase literature. My search found no paper stating "rank-1 Gram matrix ⇒ trivial Bargmann invariant" as its own result, but that is because it is too trivial to publish, not because it is new. Bargmann invariants are known to depend only on the rays and to equal the geometric phase of the closed sequence of rays. Mukunda et al. (quant-ph/9907080) and the 2025 surveys say so, so when every ray is the same, the invariant is trivial. The HUZ source is [arXiv:2501.02359](https://arxiv.org/abs/2501.02359).

- **Verdict:** not worth keeping. It is a trivial linear-algebra corollary of "dimension ≤ 1", repackaged in physics language.

Search: "Bargmann invariant rank one Gram matrix geometric phase vanishes collinear states"

Sources:
- [Mukunda et al., Bargmann invariants and geometric phases – a generalised connection (quant-ph/9907080)](https://arxiv.org/abs/quant-ph/9907080)
- [An Elementary Characterization of Bargmann Invariants (2506.17132)](https://arxiv.org/pdf/2506.17132)
- [A Survey of Bargmann Invariants (2601.01858)](https://arxiv.org/html/2601.01858v1)
- [Bargmann invariants and off-diagonal geometric phases (quant-ph/0107006)](https://arxiv.org/pdf/quant-ph/0107006)
- [Geometric phases for finite-dimensional systems (1908.03325)](https://www.arxiv.org/pdf/1908.03325)
- [PRA tpgw-v6ht](https://journals.aps.org/pra/pdf/10.1103/tpgw-v6ht)
- [Geometric Phases in Two-Level Mixing (2609.06857)](https://arxiv.org/pdf/2609.06857)
