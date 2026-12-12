# Under the hypothesis the state is always either orthogonal to its initial state or equal to it up to a phase, and it returns to it exactly

- Hypothesis: #8 Universe as a cellular automaton ([file](../../hypotheses/008-universe-as-a-cellular-automaton.md), [Lean](../../formal/H008.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [008-under-the-hypothesis-the-state-is-always-either-orthogonal-t-try3.lean](008-under-the-hypothesis-the-state-is-always-either-orthogonal-t-try3.lean)

## Result
For a world `w`, define the survival amplitude `overlap w t = ⟨ψ(0), ψ(t)⟩ = ∑ₖ conj(ψ(0)ₖ) ψ(t)ₖ`. `Result w` makes two claims.

1. **No partial overlap.** At every tick `t`, one of these holds:
   - `ψ(t)` is exactly orthogonal to the initial state, or
   - `ψ(t) = d · ψ(0)` for some phase `d` with `|d| = 1`.

   So the survival probability `|overlap|²` only ever takes the values 0 and 1.
2. **Exact revival.** There is a tick `p > 0` with `ψ(p) = d · ψ(0)` and `|d| = 1`. The universe returns exactly to its initial physical state, not just approximately.

## How it follows from the hypothesis
1. Take the ontological basis `b`, the permutation `σ` and the step phases from the hypothesis. The "no real superposition" clause at `t = 0` gives `ψ(0) = c₀ · b(i₀)` with `|c₀| = 1`, so `c₀ ≠ 0`.
2. By induction on `s`, `ψ(s) = c · b(σˢ(i₀))` with `|c| = 1`. The inductive step is `ψ(s+1) = U ψ(s) = c · U b(σˢ i₀) = (c d) · b(σ(σˢ i₀))`. Here `d` is the phase from the determinism clause.
3. Revival lemma: if `ψ(s) = c · b(i₀)` with `|c| = 1`, then `ψ(s) = (c c₀⁻¹) · ψ(0)` and `|c c₀⁻¹| = 1`.
4. No partial overlap. At tick `t`, look at the index `σᵗ(i₀)`.
   - If it equals `i₀`, step 3 gives the phase relation.
   - If it does not, then `overlap = conj(c₀) c ∑ₖ conj(b(i₀)ₖ) b(σᵗ i₀)ₖ = 0`, because `b` is orthonormal.
5. Exact revival. `σ` is a permutation of a finite set, so `p = orderOf σ > 0` and `σᵖ = 1`. Step 2 then gives `ψ(p) = c · b(i₀)`, and step 3 finishes the proof.

## Why the hypothesis is needed
Ordinary quantum dynamics mixes basis states, so the survival amplitude can have modulus strictly between 0 and 1. The counterexample is:
- a qubit with no pointer observables,
- `U` equal to the real rotation `[[3/5, −4/5], [4/5, 3/5]]`,
- `ψ(0) = (1, 0)`.

Then `ψ(1) = (3/5, 4/5)`. Its overlap with `ψ(0)` is `3/5`, which is not zero. Its second component is `4/5`, which is not zero, so `ψ(1)` is not a multiple of `ψ(0)`. The first part of Result therefore fails at `t = 1`.

```lean
/-- Survival amplitude `⟨ψ(0), ψ(t)⟩`. -/
def overlap (w : World) (t : ℕ) : ℂ := ∑ k, star (w.ψ 0 k) * w.ψ t k

def Result (w : World) : Prop :=
  (∀ t : ℕ, overlap w t = 0 ∨ ∃ d : ℂ, ‖d‖ = 1 ∧ w.ψ t = d • w.ψ 0) ∧
  (∃ p : ℕ, 0 < p ∧ ∃ d : ℂ, ‖d‖ = 1 ∧ w.ψ p = d • w.ψ 0)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English claim says the same thing as `Result`. (a) At every tick the overlap with ψ(0) is exactly zero or ψ(t) is a phase times ψ(0). (b) There is an exact revival at some p > 0. The "survival probability ∈ {0,1}" sentence follows directly. The qubit-rotation counterexample is extra commentary and does not add to the claim.
- **FROM_WILD ,  NO.** The result is basic finite mathematics, not physics:
  - **Part 1 is a restatement.** The "no real superposition" clause says ψ(t) is always a phase times a vector from an orthonormal basis. Any two such vectors are either orthogonal or equal up to phase. That is orthonormality, not a consequence of the automaton idea.
  - **Part 2 is a textbook fact.** A permutation of a finite set has finite order. Clause 3 alone also gives it: there are only finitely many basis rays, so some ψ(s) and ψ(s') share a ray (pigeonhole), and inverting U gives an exact revival.
  - **Unused or decorative parts.** The pointer observables `A k` and their eigen-clause are never used. The determinism clause is barely needed.
  - **Not specific to 't Hooft.** The conclusion holds for any finite deterministic reversible system, and for any toy model whose state stays in a fixed finite set of rays. It does not test the hypothesis's actual content: Planck-scale ontology, reproducing the Standard Model, or the limits on quantum computation.
  - **Artefact of the finite model.** Exact recurrence comes from the finite-dimensional ℂ^n setting.
- **NOVELTY ,  KNOWN.**
  - 't Hooft's own "cogwheel" models are periodic permutation dynamics with period N, and their eigenstates have the phase structure described here (arXiv:1405.1548, ch. 2).
  - Elze shows that any finite-state permutation automaton breaks down into cogwheels, so periodicity and exact recurrence are built in.
  - Poincaré recurrence and the finite order of permutations are standard.
  - Search run: "'t Hooft cogwheel model periodic permutation ontological basis finite deterministic automaton exact recurrence".
- **Verdict:** Not worth keeping. It is a near-tautological consequence of the modelling choices and is already known.

Sources:
- [The Cellular Automaton Interpretation of Quantum Mechanics (arXiv:1405.1548)](https://arxiv.org/pdf/1405.1548)
- [Elze, A Baker-Campbell-Hausdorff formula for the logarithm of permutations (arXiv:2001.11909)](https://arxiv.org/pdf/2001.11909)
- [Elze, Are quantum spins but small perturbations of ontological Ising spins? (arXiv:2008.01721)](https://arxiv.org/pdf/2008.01721)
- [Springer, 2.1 The Basic Structure of Deterministic Models](https://link.springer.com/chapter/10.1007/978-3-319-41285-6_2)
- [arXiv:2504.06883](https://arxiv.org/html/2504.06883v1)
