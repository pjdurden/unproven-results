# A one-dimensional real closed-universe Hilbert space makes every overlap symmetric under exchanging bra and ket

- Hypothesis: #22 A closed universe has only one quantum state ([file](../../hypotheses/022-a-closed-universe-has-only-one-quantum-state.md), [Lean](../../formal/H022.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [022-a-one-dimensional-real-closed-universe-hilbert-space-makes-e-try3.lean](022-a-one-dimensional-real-closed-universe-hilbert-space-makes-e-try3.lean)

## Result
Take any two closed-universe preparations a and b. Their nonperturbative overlap does not change when the bra and the ket are swapped: G(a,b) = G(b,a). In path-integral terms, gluing preparation a to the orientation reversal of b gives the same amplitude as gluing b to the reversal of a. So every overlap is real, and orientation reversal (time reversal of the preparations) is an exact symmetry of all two-boundary amplitudes. The general Hermitian rule only gives G(b,a) = conj G(a,b).

## How it follows from the hypothesis
1. **2x2 rank lemma.** Over a field, a 2x2 matrix with rank ≤ 1 has determinant 0. If the determinant were nonzero, the matrix would be a unit and its rank would be 2.
2. **Hermiticity.** Apply positivity `G_psd` to the family (a, b). The Gram matrix is Hermitian, so G(b,a) = conj G(a,b), and the norms G(a,a) and G(b,b) are real.
3. **Complex determinant.** Clause (ii) on (a, b) gives G(a,a)G(b,b) − G(a,b)G(b,a) = 0. Taking the real part and using step 2 gives Re G(a,a) · Re G(b,b) = (Re G(a,b))² + (Im G(a,b))².
4. **Real determinant.** Clause (iii) on (a, b) gives Re G(a,a) · Re G(b,b) − Re G(a,b) · Re G(b,a) = 0, which means Re G(a,a) · Re G(b,b) = (Re G(a,b))².
5. **Subtract.** Step 3 minus step 4 gives (Im G(a,b))² = 0, so Im G(a,b) = 0. By step 2, G(b,a) = conj G(a,b) = G(a,b).

## Why the hypothesis is needed
The result needs clauses (ii) and (iii) together. Positivity alone only gives G(b,a) = conj G(a,b). Rank one alone is also not enough. The world built from `phaseVec` has a complex one-dimensional nonperturbative space, yet G(0,1) = −i and G(1,0) = i. That world is the witness in `needs`.

```lean
/-- Exchanging bra and ket (orientation reversal of the gluing) leaves every
  nonperturbative closed-universe overlap unchanged. -/
def Result (w : World) : Prop :=
  ∀ a b : ℕ, w.G a b = w.G b a
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH: NO.** In Lean, Result says only that G(a,b) = G(b,a) for all a and b. The English claim goes further in three ways:
- "So every overlap is real" is not part of Result. It needs Hermiticity from `G_psd` as well as symmetry.
- "Orientation reversal (time reversal of the preparations) is an exact symmetry of all two-boundary amplitudes" is a physics reading added on top. Nothing in the model represents orientation reversal or gluing; `G` is just a kernel on ℕ × ℕ.
- The docstring calls swapping bra and ket "orientation reversal of the gluing". That is a label, not something the model contains.

The core equation matches, but the stated claim is larger than what was proved. Under the "if unsure, NO" rule, I answer NO.

**FROM_WILD: NO.** Clause (iii) is how the model encodes the word "real" in "one-dimensional and real". Result just says that again in terms of the inner product. If every prepared state is a real multiple of one state, all overlaps are real and therefore symmetric. The 2×2 determinant argument confirms the encoding is consistent but adds no physics.

The authors' own `needs` witness (`phaseVec`) shows this. It satisfies clause (ii) and fails clause (iii), and the symmetry fails along with it. So the result comes from the realness clause, not from anything deep about gravity. The wild part of the hypothesis is that the path integral collapses the space to one dimension, and the reality of overlaps does not depend on it. Rank ≤ 1 by itself does not give the result. The reality condition by itself, without the rank condition, gives the result directly. In short, this is a special case of the hypothesis restated.

**NOVELTY: KNOWN.** Harlow, Usatyuk and Zhao state outright that the closed-universe Hilbert space is "one-dimensional and real". In standard usage, a real Hilbert space means real, symmetric inner products. Swapping bra and ket in a real inner product is a textbook fact.

**Verdict:** It is consistent, but it is a restatement of the hypothesis with an overstated physics description. Not worth keeping.

Sources:
- [arXiv 2501.02359v2 (HUZ)](https://arxiv.org/html/2501.02359v2)
- [JHEP02(2026)108](https://link.springer.com/article/10.1007/JHEP02(2026)108)
- [alphaXiv overview](https://alphaxiv.org/overview/2501.02359v2)
- [On observers in holographic maps, arXiv 2503.09681](https://arxiv.org/html/2503.09681v1)
- [Quanta Magazine coverage](https://www.quantamagazine.org/cosmic-paradox-reveals-the-awful-consequence-of-an-observer-free-universe-20251119/)
