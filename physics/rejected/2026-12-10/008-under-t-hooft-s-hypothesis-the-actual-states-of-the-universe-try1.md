# Under 't Hooft's hypothesis, the actual states of the universe at any two times are either the same physical state or orthogonal

- Hypothesis: #8 Universe as a cellular automaton ([file](../../hypotheses/008-universe-as-a-cellular-automaton.md), [Lean](../../formal/H008.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [008-under-t-hooft-s-hypothesis-the-actual-states-of-the-universe-try1.lean](008-under-t-hooft-s-hypothesis-the-actual-states-of-the-universe-try1.lean)

## Result
Pick any two ticks s and t. For the actual states of the universe at those ticks, one of two things holds:

- they are the same physical state, meaning ψ(t) = c·ψ(s) for a phase c with |c| = 1, or
- they are orthogonal, meaning ⟨ψ(s), ψ(t)⟩ = 0.

In Born-rule terms, the transition probability |⟨ψ(s), ψ(t)⟩|² between the universe's own states at two times can only be 0 or 1. In a real quantum history the states can partly overlap, so this probability can fall strictly between 0 and 1. Under the hypothesis that cannot happen. The history is a sequence of perfectly distinguishable classical configurations.

## How it follows from the hypothesis
1. Take the orthonormal ontological basis `b` from the hypothesis and the clause saying the actual state is never a superposition. This gives ψ(s) = c·b_i and ψ(t) = d·b_j with |c| = |d| = 1.
2. Lemma `star_mul_self_of_norm_one`: if |c| = 1 then c̄·c = 1.
3. Case i = j. Use the phase d·c̄. Its modulus is |d|·|c| = 1. Also (d·c̄)·ψ(s) = d·(c̄·c)·b_i = d·b_i = ψ(t). So ψ(t) is a phase multiple of ψ(s).
4. Lemma `overlap_smul`: the overlap is sesquilinear, so ⟨c·u, d·v⟩ = c̄·d·⟨u, v⟩.
5. Case i ≠ j. By step 4 the overlap is c̄·d·⟨b_i, b_j⟩. Orthonormality gives ⟨b_i, b_j⟩ = 0, so the overlap is 0.

## Why the hypothesis is needed
Take a qubit that evolves by the Pauli-X unitary and starts in ψ(0) = (3/5, 4/5). Then ψ(1) = (4/5, 3/5).

- **Not orthogonal:** the overlap of ψ(0) and ψ(1) is 24/25, which is not 0.
- **Not the same state:** suppose ψ(1) = c·ψ(0). The components give 4/5 = 3c/5 and 3/5 = 4c/5. Taking 20 times the first equation minus 15 times the second gives 7 = 0, which is false.

This world satisfies every modelling assumption in `World`, yet the conclusion fails. The reason is that its actual state is a genuine superposition.

```lean
/-- Quantum overlap `⟨u, v⟩ = ∑ conj(u k) v k`. -/
def overlap {n : ℕ} (u v : Fin n → ℂ) : ℂ := ∑ k, star (u k) * v k

/-- Any two actual states of the universe, at any two times, are either the same
physical state (equal up to a phase) or perfectly distinguishable (orthogonal). -/
def Result (w : World) : Prop :=
  ∀ s t : ℕ, (∃ c : ℂ, ‖c‖ = 1 ∧ w.ψ t = c • w.ψ s) ∨ overlap (w.ψ s) (w.ψ t) = 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The headline claim and the two-case statement match `Result` exactly: for every s and t, either ψ(t) is a phase times ψ(s) or the overlap is 0. Saying the Born probability is 0 or 1 is an equivalent restatement. One sentence goes a little too far: "The history is a sequence of perfectly distinguishable classical configurations." `Result` says nothing about configurations or about anything being classical. That is interpretation, though, not an extra mathematical claim. The Pauli-X example in the English (ψ(0) = (3/5, 4/5), overlap 24/25, and no phase c works) is arithmetically correct. It is not the `notAlways` witness in the Lean, which shows a different thing: that the hypothesis is not trivially true.
- **FROM_WILD: NO.** The proof uses only clause 3 ("ψ t = c · b i") and the orthonormality of b. Determinism (σ and U) and the pointer observables are never used. Once you assume that every actual state is a unit-phase multiple of a vector from one fixed orthonormal basis, it follows immediately that any two of them are equal up to phase or orthogonal. That is just orthonormality applied to two basis vectors. The result is clause 3 seen from a slightly different angle, a restatement of the no-superposition assumption rather than a consequence of anything deeper. It does need the wild part, since it fails without it, but only in a decorative, one-step way. It also tells us nothing about the stated "If true" consequence (quantum computers versus Planck-scale classical computers) or about any dynamics.
- **NOVELTY: KNOWN.** 't Hooft says this directly. The ontological states form an orthonormal basis, the universe is always in one of them, and the automaton permutes them, so transition amplitudes between ontological states are 0 or a phase. Superpositions are only "templates." See arXiv:1405.1548, and Elze 1711.00324 for the follow-up critique that this rigidity forces very primitive dynamics.
- **Verdict:** not worth keeping. It is a correct but trivial unpacking of the hypothesis's own definition, and it is already in the source.

Sources:
- [The Cellular Automaton Interpretation of Quantum Mechanics (arXiv:1405.1548)](https://arxiv.org/pdf/1405.1548)
- [arXiv:1405.1548v1](https://www.arxiv.org/pdf/1405.1548v1)
- [Elze, arXiv:1711.00324](https://arxiv.org/abs/1711.00324v2)
- [ar5iv 1711.00324](https://ar5iv.labs.arxiv.org/html/1711.00324)
- [Multipartite Cellular Automata and the Superposition Principle (arXiv:1604.04201)](https://arxiv.org/pdf/1604.04201)
- [arXiv:0908.3408](https://arxiv.org/pdf/0908.3408)
- [core.ac.uk 191289618](https://core.ac.uk/download/191289618.pdf)
