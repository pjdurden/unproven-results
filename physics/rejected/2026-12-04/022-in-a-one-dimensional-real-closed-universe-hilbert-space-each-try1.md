# In a one-dimensional real closed-universe Hilbert space, each squared amplitude equals the product of the two norms

- Hypothesis: #22 A closed universe has only one quantum state ([file](../../hypotheses/022-a-closed-universe-has-only-one-quantum-state.md), [Lean](../../formal/H022.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [022-in-a-one-dimensional-real-closed-universe-hilbert-space-each-try1.lean](022-in-a-one-dimensional-real-closed-universe-hilbert-space-each-try1.lean)

## Result
Take any two closed-universe preparations a and b. Their nonperturbative overlap G(a,b) satisfies

  G(a,b)² = G(a,a) · G(b,b)

as complex numbers, with no complex conjugate. The ordinary Cauchy-Schwarz bound only gives |G(a,b)|² ≤ G(a,a)G(b,b). Here the bound is reached with equality, which means every pair of normalized prepared states has fidelity 1. On top of that, every overlap is real: it equals ±√(G(a,a)G(b,b)). The path integral therefore cannot produce any relative phase between two preparations except a sign.

## How it follows from the hypothesis
1. A 2×2 matrix over a field with rank ≤ 1 has determinant 0. If the determinant were nonzero, the matrix would be invertible and its rank would be 2.
2. Apply part (ii) of the hypothesis to the family (a, b). The determinant of the complex Gram matrix vanishes: G(a,a)G(b,b) − G(a,b)G(b,a) = 0. Take the real part of this.
3. Apply part (iii) to the same family. The determinant of the real Gram matrix vanishes: Re G(a,a)·Re G(b,b) − Re G(a,b)·Re G(b,a) = 0.
4. Positive semidefiniteness makes G Hermitian. So G(a,a) and G(b,b) are real, Re G(b,a) = Re G(a,b), and Im G(b,a) = −Im G(a,b).
5. Subtract step 3 from the real part of step 2. This leaves (Im G(a,b))² = 0, so G(a,b) is real.
6. With G(a,b) real, step 3 becomes G(a,b)² = G(a,a)G(b,b). Comparing real and imaginary parts gives the complex identity.

## Why the hypothesis is needed
Consider the world whose states are |0⟩ and i|0⟩ (`phaseVec`). Its Gram matrices are positive semidefinite and have complex rank 1. But G(0,1) = −i, so G(0,1)² = −1, while G(0,0)G(1,1) = 1. Complex one-dimensionality alone is therefore not enough. The "real" part of the claim (iii) is what removes the phase.

```lean
/-- Every squared transition amplitude between prepared closed-universe states equals
  the product of their norms (no complex conjugation): overlaps are real and saturate
  Cauchy-Schwarz. -/
def Result (w : World) : Prop :=
  ∀ a b : ℕ, w.G a b ^ 2 = w.G a a * w.G b b
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim says the same thing as `Result`: G(a,b)² = G(a,a)·G(b,b) as complex numbers. The extra statements in the English all follow from `Result` together with the PSD field (`G_psd`) that every `World` carries. G(a,a) and G(b,b) are real and ≥ 0, so G(a,b)² is real and ≥ 0. That makes G(a,b) real, equal to ±√(G(a,a)G(b,b)), and gives fidelity 1. "No relative phase except a sign" is an interpretation, but it is a correct one. One small caveat: "normalized states have fidelity 1" means nothing for null preparations, where G(a,a) = 0. That is too minor to change the verdict.
- **From the wild part.** No. The result is the k = 2 case of hypothesis parts (ii) and (iii), restated. A rank ≤ 1 Gram matrix has zero 2×2 minors, and that is all. The key wild content is "the real Gram matrix has rank ≤ 1". That is close to a definition of "every state is a real multiple of one vector", and the result is just the 2×2 determinant of that statement. Part (i), the claim that the space is nonzero, is never used. The physics in the hypothesis (wormholes, extremal surfaces, the perturbative-vs-nonperturbative gap, `pert_indep`) does not enter the result at all. The `phaseVec` counterexample shows only that (iii) adds something beyond (ii) in the model. It does not show that the result says anything new about physics. In a real one-dimensional Hilbert space, |a⟩ = α|ψ⟩ and |b⟩ = β|ψ⟩ with α, β real, so ⟨a|b⟩² = ⟨a|a⟩⟨b|b⟩ is immediate. This is a special case of the hypothesis, not a consequence of it.
- **Novelty.** It is known. It is a direct consequence of the "one-dimensional and real" claim, and it matches the rank-one Gram-matrix arguments in the source literature. HUZ cite "one-dimensional and real" as their starting point. Usatyuk–Wang–Zhao compute overlaps of closed-universe states, and replica-wormhole calculations give a Gram matrix of rank one. Equality in Cauchy–Schwarz for real rank-1 Gram matrices is textbook linear algebra. I ran one search (Harlow Usatyuk Zhao, closed universe, one-dimensional Hilbert space, real overlaps). It turned up nothing presenting this as a new result, but the first two points already make it unpublishable as a result.
- **Verdict: not worth keeping.** It is a trivial special case of the hypothesis's own definition.

Sources:
- [arXiv:2501.02359 v1 (HUZ)](https://arxiv.org/html/2501.02359v1)
- [arXiv:2501.02359 v2](https://arxiv.org/html/2501.02359v2)
- [JHEP 02 (2026) 108](https://link.springer.com/article/10.1007/JHEP02(2026)108)
- [SciPost submission (Usatyuk–Wang–Zhao)](https://scipost.org/submissions/scipost_202406_00057v1)
- [arXiv:2503.09681](https://arxiv.org/html/2503.09681v1)
