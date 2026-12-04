# Transition amplitudes between closed-universe states are reversal symmetric

- Hypothesis: #22 A closed universe has only one quantum state ([file](../../hypotheses/022-a-closed-universe-has-only-one-quantum-state.md), [Lean](../../formal/H022.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [022-transition-amplitudes-between-closed-universe-states-are-rev-try1.lean](022-transition-amplitudes-between-closed-universe-states-are-rev-try1.lean)

## Result
For any two closed-universe states a and b prepared by the gravitational path integral, the nonperturbative overlap is the same in both directions: G(a,b) = G(b,a). Put another way, ⟨a|b⟩ = ⟨b|a⟩. Every amplitude is real, so no relative phase or interference phase between prepared states can be observed.

## How it follows from the hypothesis
1. **Hermiticity (`herm`).** G is positive semidefinite on the family (a,b), so it is Hermitian: star G(b,a) = G(a,b). Taking real and imaginary parts gives Re G(b,a) = Re G(a,b) and Im G(b,a) = −Im G(a,b). With a = b, Im G(a,a) = 0.
2. **Rank ≤ 1 means a zero determinant (`det_eq_zero_of_rank_le_one`).** A 2×2 matrix with nonzero determinant is invertible, so its rank is 2. Rank ≤ 1 therefore forces the determinant to be 0.
3. **Complex part of the hypothesis.** Clause (ii) on the family (a,b) gives G(a,a)G(b,b) − G(a,b)G(b,a) = 0. Taking the real part and using step 1 gives Re G(a,a)·Re G(b,b) = (Re G(a,b))² + (Im G(a,b))².
4. **Real part of the hypothesis.** Clause (iii) on the same family gives Re G(a,a)·Re G(b,b) = (Re G(a,b))².
5. **Combining steps 3 and 4.** Subtracting one from the other gives (Im G(a,b))² = 0, so Im G(a,b) = 0. Step 1 then gives G(b,a) = G(a,b).

## Why the hypothesis is needed
Positive semidefiniteness alone only gives G(b,a) = conj G(a,b). Even a one-dimensional complex Hilbert space can carry phases. In the world with feature vectors 1 (for state 0) and i (for every other state), G(0,1) = −i but G(1,0) = i, so the Result fails there. The reality clause (iii) is what removes the phase, and it only works together with the rank-1 clause (ii).

```lean
/-- Reversal symmetry of nonperturbative closed-universe amplitudes:
  the overlap of any two prepared states is the same in both directions. -/
def Result (w : World) : Prop :=
  ∀ a b : ℕ, w.G a b = w.G b a
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH fails.** The Result in Lean states only that G(a,b) = G(b,a). The English goes further: it says "every amplitude is real" and "no relative phase or interference phase between prepared states can be observed." Reality doesn't follow from symmetry alone; you also need Hermiticity from the World model. The interference claim is a physical reading the formal statement doesn't contain. Calling G(a,b) a "transition amplitude" is also a stretch, since it is the overlap of two path-integral preparations, not a dynamical transition. The "reversal symmetry" framing makes this sound like a T-symmetry result, which it isn't.
- **FROM_WILD fails.** The Result is basically the "real" half of "one-dimensional and real" said again in other words. Clause (iii) says the realified Gram matrices have rank ≤ 1, which formalizes "every state is a real multiple of one state." Saying the inner product among such states is real and symmetric is close to what "real Hilbert space" means. Once you have Hermiticity from positive semidefiniteness, plus rank ≤ 1 for both the complex and the real Gram matrices, the rest is a 2×2 determinant calculation. Clause (i) (some state has nonzero norm) is never used. The wild part of the claim is the one-dimensional collapse: a perturbatively infinite space becoming dimension 1. That part does no work here, because `pert` and `pert_indep` are never touched. The counterexample `notAlways` shows only that "real" is an independent clause, and the Result is just that clause's content.
- **NOVELTY: known.** In HUZ the reality is built in from the start. They argue that CRT must be a gauge symmetry in quantum gravity, so a closed universe has a natural real structure. That is why their encoding map uses an orthogonal map O rather than a unitary one. A real inner product, symmetric under a↔b, is therefore an input of the literature, not a new consequence. The search found no work presenting it as a separate result, because it is already part of the meaning of "real" in the hypothesis.
- **Verdict:** Not worth keeping. It restates part of the hypothesis, and the English oversells it.

Sources:
- [arXiv:2501.02359 v1 (HTML)](https://arxiv.org/html/2501.02359v1)
- [arXiv:2501.02359 v2 (HTML)](https://arxiv.org/html/2501.02359v2)
- [alphaxiv overview](https://alphaxiv.org/overview/2501.02359v2)
- [JHEP 02 (2026) 108](https://link.springer.com/article/10.1007/JHEP02(2026)108)
- [Quanta Magazine article](https://quantamagazine.org/cosmic-paradox-reveals-the-awful-consequence-of-an-observer-free-universe-20251119)
