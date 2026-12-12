# A balanced presentation of the trivial group that stays AC-inequivalent to the trivial one even when moves may be undone

- Hypothesis: #34 Andrews-Curtis conjecture fails ([file](../../hypotheses/034-andrews-curtis-conjecture-fails.md), [Lean](../../formal/H034.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [034-a-balanced-presentation-of-the-trivial-group-that-stays-ac-i-try2.lean](034-a-balanced-presentation-of-the-trivial-group-that-stays-ac-i-try2.lean)

## Result
Call two balanced presentations AC-equivalent if one can be turned into the other by a finite chain of steps. Each step is either an Andrews-Curtis move or the reverse of one. The trivial presentation may be the starting point, the end point, or neither.

Result: for some n there is a balanced presentation of the trivial group on n generators that is not AC-equivalent in this two-way sense to the trivial presentation. In particular, no sequence of AC moves starting from the trivial presentation ⟨x₁,…,xₙ ∣ x₁,…,xₙ⟩ ever reaches it.

The hypothesis only rules out one-directional chains that end at the trivial presentation. The Result rules out every chain in which each link is traversed in either direction. A chain like that can wander through presentations that are reachable from both ends without being reducible, so the Result is formally much stronger. The hypothesis supplies the obstruction, and the work is to show that it survives arbitrary back-and-forth traversal.

## How it follows from the hypothesis
1. **Every AC move can be undone by AC moves** (`acStep_symm`).
   - Inversion is undone by inverting again.
   - Conjugation by g is undone by conjugating by g⁻¹.
   - A swap is undone by the same swap.
   - The product move rᵢ ↦ rᵢrⱼ (i ≠ j) is undone by three moves: invert rⱼ, multiply rᵢ by it to get rᵢrⱼrⱼ⁻¹ = rᵢ, then invert rⱼ back. Each of the three new tuples is checked pointwise.
2. **AC-reachability is symmetric** (`rtg_symm`). This follows by induction on the chain from step 1.
3. **Two-way chains collapse to one-way chains** (`sym_to_rtg`). By induction, each backward link in a chain of forward and backward moves is replaced by the forward sequence from step 1.
4. **Conclusion.** Take the counterexample r given by the hypothesis. If a two-way chain joined the trivial presentation to r, step 3 would give a forward chain from the trivial presentation to r. Step 2 would reverse it into a forward chain from r to the trivial presentation, contradicting the hypothesis.
5. **Converse** (`reverse`). A forward chain from r to the trivial presentation reverses (step 2) to a forward chain from the trivial presentation to r. That is in particular a two-way chain. So the Result is equivalent to the hypothesis, which shows that the two-way formulation loses nothing.

## Why the hypothesis is needed
The Result asserts that a specific presentation of the trivial group can never be connected to the trivial presentation. If the Andrews-Curtis conjecture holds, every balanced presentation of the trivial group reduces to the trivial one by forward moves. That reduction is in particular a two-way chain, so the Result would be false. The Result therefore cannot be proved without an input that denies the conjecture. The `reverse` theorem shows it is exactly as strong as the hypothesis, so it cannot be obtained from anything weaker.

```lean
/-- One step of AC-equivalence: an AC move applied forwards or backwards. -/
def ACEquivStep {n : ℕ} (r s : Fin n → FreeGroup (Fin n)) : Prop :=
  ACStep r s ∨ ACStep s r

/-- Some balanced presentation of the trivial group is not connected to the trivial
presentation by any chain of AC moves, each applied in either direction. -/
def Result : Prop :=
  ∃ n : ℕ, ∃ r : Fin n → FreeGroup (Fin n),
    PresentsTrivial r ∧
      ¬ Relation.ReflTransGen ACEquivStep (fun i => FreeGroup.of i) r
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The stated claim ("some balanced presentation of the trivial group is not AC-equivalent to the trivial one, with moves allowed in either direction") does say what `Result` says. But the write-up calls the Result "formally much stronger" than the hypothesis. That's misleading, and its own `reverse` theorem shows the two are equivalent. I'm counting the claim as a match and the framing as an overclaim.
- **From wild: no.** The hypothesis isn't used in any real way. `Result` just restates it with one standard fact added: every AC move can be undone by AC moves, so AC-reachability is symmetric and "two-way" chains reduce to one-way chains. The paper's own `reverse` proof confirms `Result ↔ Hypothesis`. All the work in the proof is that bookkeeping step. Nothing new comes out of the hypothesis that the hypothesis didn't already say.
- **Novelty: known.** AC-equivalence is defined as an equivalence relation in the standard literature, and the moves being invertible is mentioned in passing. Saying the conjecture fails means exactly that the AC-equivalence class of the trivial presentation misses some balanced presentation of the trivial group. Search: "Andrews-Curtis moves invertible AC-equivalence equivalence relation balanced presentation". Sources:
  - [Conjugacy search problem and the Andrews–Curtis conjecture (arXiv 1609.00325)](https://arxiv.org/pdf/1609.00325)
  - [The complexity of balanced presentations and the Andrews-Curtis conjecture (arXiv 1504.04187)](https://arxiv.org/pdf/1504.04187)
  - [arXiv 2501.18601](https://arxiv.org/html/2501.18601v1)
  - [On the Andrews-Curtis groups (arXiv 2305.11838)](https://arxiv.org/pdf/2305.11838)
  - [Wikipedia: Andrews–Curtis conjecture](https://en.wikipedia.org/wiki/Andrews%E2%80%93Curtis_conjecture)
- **Verdict:** not worth keeping. It's an equivalent restatement dressed up as a strengthening.
