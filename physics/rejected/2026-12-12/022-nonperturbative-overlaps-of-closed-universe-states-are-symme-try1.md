# Nonperturbative overlaps of closed-universe states are symmetric under bra-ket exchange

- Hypothesis: #22 A closed universe has only one quantum state ([file](../../hypotheses/022-a-closed-universe-has-only-one-quantum-state.md), [Lean](../../formal/H022.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [022-nonperturbative-overlaps-of-closed-universe-states-are-symme-try1.lean](022-nonperturbative-overlaps-of-closed-universe-states-are-symme-try1.lean)

## Result

In every World satisfying the hypothesis, the nonperturbative inner product is symmetric under swapping bra and ket:

  G(a, b) = G(b, a) for all preparations a, b.

The path integral only guarantees Hermiticity, G(b, a) = conj G(a, b). The hypothesis upgrades this to plain symmetry. So every overlap between prepared closed-universe states is a real number. The overlap computed from a preparation a to a preparation b equals the overlap from b to a, with no relative phase. In particular, interference between closed-universe preparations carries no complex (Berry-type or T-odd) phase information at all.

## How it follows from the hypothesis

1. **Lemma `det_eq_zero_of_rank_le_one`.** A 2x2 matrix over a field with rank at most 1 has determinant zero. If the determinant were nonzero, the matrix would be a unit and its rank would be 2.
2. Fix a and b and look at the two-element family (a, b). PSD gives Hermiticity of its Gram matrix. Reading off entries gives conj G(b,a) = G(a,b) and conj G(a,a) = G(a,a). So Re G(b,a) = Re G(a,b), Im G(b,a) = -Im G(a,b), and Im G(a,a) = 0.
3. Clause (ii), complex rank at most 1, applied to the family (a, b) together with step 1 gives G(a,a)G(b,b) - G(a,b)G(b,a) = 0. Taking real parts gives an identity in the components.
4. Clause (iii), real rank at most 1, applied to the same family gives Re G(a,a) Re G(b,b) - Re G(a,b) Re G(b,a) = 0.
5. Subtract (4) from the real part of (3) and use the relations from step 2. This leaves Im G(a,b)^2 = 0, so Im G(a,b) = 0.
6. So G(a,b) and G(b,a) have equal real parts by step 2. Their imaginary parts are 0 and -0. By `Complex.ext` they are equal.

## Why the hypothesis is needed

Take the World with Kronecker perturbative product and G = featKernel phaseVec. It is a genuine positive semidefinite inner product of complex rank 1, so it satisfies everything except reality. Here G(0,1) = 1 · conj(i) = -i but G(1,0) = i · 1 = i, so the symmetry fails. In this world (ii) holds but (iii) does not. The reality clause of the wild claim is what forces symmetry, and complex one-dimensionality alone does not.

```lean
/-- Bra-ket exchange symmetry of the nonperturbative inner product:
  every overlap of prepared closed-universe states equals its reverse. -/
def Result (w : World) : Prop := ∀ a b : ℕ, w.G a b = w.G b a
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The formal Result only says G(a,b) = G(b,a). With Hermiticity (which comes from G_psd), that is the same as saying every G(a,b) is real. So "every overlap is a real number" matches the Result. The English goes further, though. It says interference "carries no complex (Berry-type or T-odd) phase information at all." That is physics interpretation the Result does not state. The model also never formalises T-odd quantities or Berry phases. The claim says more than the Result, so the answer is NO.
- **FROM_WILD:** The Result is a restatement of clause (iii), the "real" part of the hypothesis. In Harlow–Usatyuk–Zhao (HUZ), "the Hilbert space is real" means the states are real multiples of one vector, so the inner products are real. Given Hermiticity, real inner products are exactly the same thing as symmetric ones. The Lean encoding of "real" as rank(Re G) ≤ 1 is a roundabout way of writing this, and the 2×2 determinant argument just undoes that encoding. It is linear algebra (a Hermitian, rank-1 matrix whose real part also has rank ≤ 1 is real) and adds no physics. The claim that "the reality clause is what forces symmetry" admits the Result is that clause restated. The surprising parts of the hypothesis are the collapse to one dimension and the gap between perturbative and nonperturbative physics (pert_indep), and the proof never uses them in a meaningful way. Clause (ii) is only an extra step in the algebra.
- **NOVELTY:** The HUZ abstract itself says the Hilbert space is "one-dimensional and real". Real overlaps (equivalently, symmetric overlaps) between path-integral-prepared states are part of what "real" means in the source. So this is known content. Search used: "Harlow Usatyuk Zhao closed universe Hilbert space one-dimensional real inner product".
- **Verdict:** Not worth keeping. The Result restates the hypothesis's reality clause using a fact from linear algebra.

Sources:
- [arXiv:2501.02359v2 (HUZ)](https://arxiv.org/html/2501.02359v2)
- [JHEP02(2026)108](https://link.springer.com/article/10.1007/JHEP02(2026)108)
- [Quanta Magazine coverage](https://www.quantamagazine.org/cosmic-paradox-reveals-the-awful-consequence-of-an-observer-free-universe-20251119/)
- [arXiv:2503.09681 (related work on observers)](https://arxiv.org/html/2503.09681v1)
