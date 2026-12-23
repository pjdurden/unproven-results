# Information loss needs a Hilbert space of dimension at least two

- Hypothesis: #43 Black holes really destroy information ([file](../../hypotheses/043-black-holes-really-destroy-information.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [043-information-loss-needs-a-hilbert-space-of-dimension-at-least-try1.lean](043-information-loss-needs-a-hilbert-space-of-dimension-at-least-try1.lean)

## Result
In any world where black-hole evaporation turns some normalised pure state into a mixed state, the space of asymptotic states has dimension at least 2. A system with only one level cannot lose information, whatever trace-preserving evaporation map it has.

## How it follows from the hypothesis
1. Take the normalised pure state ψ with `purity (evap |ψ⟩⟨ψ|) < 1`. Split into cases by the dimension n.
2. If n = 0, then `star ψ ⬝ᵥ ψ` is an empty sum, so it equals 0. That contradicts the normalisation `= 1`.
3. If n = 1, every matrix is 1×1, so it is fixed by its trace (`trace A = A 0 0`). Evaporation preserves trace (probability conservation), so `evap(|ψ⟩⟨ψ|) = |ψ⟩⟨ψ|`.
4. The given lemma `purity_one` says a normalised pure state on a one-dimensional space has purity exactly 1. That contradicts `purity < 1`.
5. So n ≥ 2.

## Why the hypothesis is needed
`unitaryWorld` has dimension 1 and identity evolution, so `2 ≤ n` fails there. The bound comes only from information actually being lost. Without the hypothesis there is no lower bound on the dimension.

```lean
/-- The asymptotic Hilbert space has at least two dimensions. -/
def Result (w : World) : Prop := 2 ≤ w.n
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** Result says `2 ≤ w.n`, and the English claim says exactly that: the dimension is at least 2. The extra sentence ("a system with only one level cannot lose information under any trace-preserving map") is just the same statement turned around. It claims nothing more.
- **FROM_WILD:** No. The bound comes from the modelling setup, not from the claim that information is destroyed:
  - If n = 0, no state can be normalised.
  - If n = 1, the only normalised density matrix is [1], and any trace-preserving map must send it to itself.
  - So the statement "a pure state becomes mixed" can only be true when n ≥ 2, under any interpretation of black holes, unitary or not.
  - The hypothesis is only used as "some channel sends a pure state to a non-pure one." That says nothing about Hawking evaporation, Unruh–Wald, or holography. Replace "black hole" with any decoherence process and the theorem is unchanged.
  - The real content is basic linear algebra: a 1×1 matrix is determined by its trace, and there are no mixed states in dimension 1. This is just how density matrices are set up, so it is a definitional triviality. It is not a consequence of the physics.
- **NOVELTY:** Well known. Textbooks note that a 1-dimensional Hilbert space has a single density matrix, which is pure. The qubit, where I/2 lives, is the smallest space with a mixed state. One search turned up no paper stating this as a result, which is expected because it is too trivial to publish.
  - Sources: [UMD CMSC657 Lecture 4](https://cs.umd.edu/class/fall2024/cmsc657/Lecture-4.pdf), [Quantum operation (Wikipedia)](https://Www.Wikipedia.org/wiki/Kraus_operator), [Physical transformations between quantum states](https://ar5iv.arxiv.org/html/1203.5547).
- **Verdict:** Discard. It is a vacuous dimension count that holds whatever is true about black-hole information loss.
