# Closed-universe overlaps are symmetric and carry no geometric phase

- Hypothesis: #22 A closed universe has only one quantum state ([file](../../hypotheses/022-a-closed-universe-has-only-one-quantum-state.md), [Lean](../../formal/H022.lean))
- Date: 2026-11-26
- Status: REJECTED
- Lean: [022-closed-universe-overlaps-are-symmetric-and-carry-no-geometri-try3.lean](022-closed-universe-overlaps-are-symmetric-and-carry-no-geometri-try3.lean)

## Result
Take any world where the nonperturbative Hilbert space of the closed universe is one-dimensional and real. Then two things hold for its inner product G.

1. **Swap symmetry.** For any two preparations a and b, G(a,b) = G(b,a). Exchanging bra and ket does not change the overlap, so complex conjugation acts trivially on every amplitude.
2. **No geometric phase.** For any three preparations a, b and c, the Bargmann invariant equals the product of the three norms: G(a,b) G(b,c) G(c,a) = G(a,a) G(b,b) G(c,c). The Pancharatnam/Berry phase around every triangle of states is therefore trivial, and every such loop has maximal modulus.

The perturbative inner product puts no limit on these phases. The nonperturbative one rules them out completely.

## How it follows from the hypothesis
1. **Hermiticity.** For a pair (a,b), positive semidefiniteness of the Gram matrix makes it Hermitian. So Re G(b,a) = Re G(a,b) and Im G(b,a) = -Im G(a,b). For a = b this gives Im G(a,a) = 0.
2. **Singular square Gram matrices.** If a square matrix of size n ≥ 2 had nonzero determinant, it would be invertible and have rank n. A rank of at most 1 therefore forces its determinant to be 0.
3. **The complex pair Gram matrix is singular.** By (ii), G(a,a)G(b,b) = G(a,b)G(b,a). Taking real parts gives Re G(a,a) Re G(b,b) - Im G(a,a) Im G(b,b) = Re G(a,b) Re G(b,a) - Im G(a,b) Im G(b,a).
4. **The real pair Gram matrix is singular.** By (iii), Re G(a,a) Re G(b,b) = Re G(a,b) Re G(b,a).
5. **Every overlap is real.** Combine steps 1, 3 and 4 in a linear combination to get (Im G(a,b))² = 0. So every overlap is real, and with step 1 the inner product is symmetric.
6. **The real 3×3 Gram matrix is singular.** For a triple, step 2 applied to (iii) gives det Re G = 0. Expanding the determinant, using symmetry to write x = G(a,b), y = G(b,c), z = G(c,a), and substituting the pair relations x² = AB, y² = BC, z² = CA from step 4, gives 0 = 2xyz - 2ABC. Here A, B and C are the three norms. Hence xyz = ABC.
7. **Back to complex numbers.** Every G(a,b) is the complex embedding of its real part (step 5). So both statements lift from ℝ to ℂ.

## Why the hypothesis is needed
Take the Kronecker perturbative inner product together with the rank-one kernel G = v v*, where v₀ = 1 and vₐ = i for a ≥ 1. This world satisfies every axiom of `World`. Its Hilbert space is even one-dimensional over ℂ, but it is not real. In it, G(0,1) = -i while G(1,0) = i, so swap symmetry fails. Complex one-dimensionality alone is therefore not enough. The reality part of the claim is what removes the phases, and the proof uses both rank conditions.

```lean
open scoped ComplexOrder
open scoped Matrix

/-- The nonperturbative closed-universe inner product is symmetric under exchanging
  bra and ket, and every three-state Bargmann invariant equals the product of the
  norms (no geometric phase). -/
def Result (w : World) : Prop :=
  (∀ a b : ℕ, w.G a b = w.G b a) ∧
  (∀ a b c : ℕ, w.G a b * w.G b c * w.G c a = w.G a a * w.G b b * w.G c c)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH fails.**
  - The English says more than Result does. "The perturbative inner product puts no limit on these phases" appears nowhere in Result, and nothing proves it.
  - The English also says "the reality part of the claim is what removes the phases". That is wrong for the Bargmann half. If the space is only complex one-dimensional, G(a,b) = v_a·conj(v_b), so G(a,b)G(b,c)G(c,a) = |v_a|²|v_b|²|v_c|² = G(a,a)G(b,b)G(c,c) already. The paper's own counterexample (phaseVec) satisfies the no-geometric-phase identity. It only breaks swap symmetry.
  - So the "Why the hypothesis is needed" section misstates which assumption does the work.
- **FROM_WILD fails.**
  - Result just unpacks what "one-dimensional and real" means. Every prepared state is a real multiple r_a of one vector, so G(a,b) = r_a·r_b·‖ψ‖². Symmetry follows immediately, and so does xyz = ABC.
  - A one-dimensional space has no room for a Pancharatnam/Berry phase. That is a textbook fact: a phase around a loop needs at least two states that are not collinear in projective space.
  - The 7-step proof is a roundabout way to rebuild this from rank conditions. Its only real content is that the Lean encoding of "real" (Re G has rank ≤ 1) plus Hermiticity forces Im G = 0. That is a consistency check on the model, not physics drawn from the wild claim.
  - Nothing here depends on wormholes, path integrals or the perturbative/nonperturbative contrast. The `pert` field is never used, so it is decorative.
- **NOVELTY: KNOWN.**
  - The claim that geometric phases vanish in a one-dimensional (or real) Hilbert space is standard. A real inner product with every overlap a real product r_a·r_b is symmetric by definition.
  - HUZ themselves state that the space is one-dimensional *and real*, which already means G is real and symmetric.
  - The search turned up no paper that frames this in terms of Bargmann invariants. That is because the statement is too trivial to publish, not because it is new.
- **Verdict:** Not worth keeping. It is a restatement of the hypothesis, and the English oversells it and attributes the phase result to the wrong assumption.
- **Search:** "Harlow Usatyuk Zhao closed universe one-dimensional Hilbert space real inner product Bargmann invariant geometric phase". Sources: [arXiv 2501.02359v2](https://arxiv.org/html/2501.02359v2), [JHEP 02(2026)108](https://link.springer.com/article/10.1007/JHEP02(2026)108), [Quanta, Nov 2025](https://www.quantamagazine.org/cosmic-paradox-reveals-the-awful-consequence-of-an-observer-free-universe-20251119/?id=1), [arXiv 2503.09681](https://arxiv.org/html/2503.09681v1).
