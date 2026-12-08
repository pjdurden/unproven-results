# If Andrews–Curtis fails, two trivial-group presentations on at least 2 generators are not AC-connected

- Hypothesis: #34 Andrews-Curtis conjecture fails ([file](../../hypotheses/034-andrews-curtis-conjecture-fails.md), [Lean](../../formal/H034.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [034-if-andrews-curtis-fails-two-trivial-group-presentations-on-a-try1.lean](034-if-andrews-curtis-fails-two-trivial-group-presentations-on-a-try1.lean)

## Result
Suppose the Andrews–Curtis conjecture fails. Then for some n ≥ 2 there are two balanced presentations of the trivial group on n generators that no chain of AC moves can join, even when each move may be used forwards or backwards. So the presentations of the trivial group on n generators fall into at least two AC classes, and this happens with at least 2 generators. The converse also holds, so the Result is equivalent to the hypothesis.

## How it follows from the hypothesis
1. Every AC move can be undone by AC moves (`step_symm`).
   - Inverting a relator undoes itself.
   - Conjugating by g is undone by conjugating by g⁻¹.
   - A swap undoes itself.
   - Replacing rᵢ by rᵢrⱼ (with i ≠ j) is undone in three moves: invert rⱼ, multiply rᵢ by the new relator rⱼ⁻¹, then invert rⱼ again.
2. So if a chain of moves used in either direction joins two presentations, a chain of forward moves alone leads from the first to the second (`connected_reach`).
3. The trivial presentation ⟨x₁,…,xₙ | x₁,…,xₙ⟩ presents the trivial group. Its relators generate the free group, so their normal closure is the whole group (`triv_presents`).
4. With one generator, every balanced presentation of the trivial group reduces to the trivial one (`one_case`):
   - Every element of the free group on one generator x is a power of x. So this group is commutative, and the normal closure of the relator r is just the subgroup ⟨r⟩.
   - Write r = xᵐ. The normal closure is the whole group, so x = rᵏ = x^(mk) for some k.
   - The homomorphism to ℤ that sends x to 1 gives mk = 1, so m = ±1.
   - Then r is already x, or one inversion turns it into x.
5. With zero generators every presentation is already the trivial one. Steps 4 and 5 cover every n < 2 (`small_case`), so the counterexample given by the hypothesis has n ≥ 2.
6. Take the counterexample r and the trivial presentation from step 3. By step 2, a two-way chain between them would give a forward chain from r to the trivial presentation, and the hypothesis rules that out.

For the converse: if every presentation of the trivial group reduced to the trivial one, any two of them could be joined through it (`lift_or`, `conn_symm`, `conn_trans`).

## Why the hypothesis is needed
The Result is equivalent to the hypothesis (see `reverse`). Proving it outright would therefore produce a certified counterexample to the Andrews–Curtis conjecture, which is an open problem. The hypothesis is what supplies a presentation that cannot be reduced. The other steps carry that presentation over to the two-way notion of AC-connectedness and show its rank is at least 2.

```lean
/-- Two lists of relators are joined by a chain of AC moves, each used forwards or backwards. -/
def ACConnected {n : ℕ} (r s : Fin n → FreeGroup (Fin n)) : Prop :=
  Relation.ReflTransGen (fun a b => ACStep a b ∨ ACStep b a) r s

def Result : Prop :=
  ∃ n : ℕ, 2 ≤ n ∧ ∃ r s : Fin n → FreeGroup (Fin n),
    PresentsTrivial r ∧ PresentsTrivial s ∧ ¬ ACConnected r s
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: The English text says what Result says. It also notes that the converse holds, which is accurate and adds nothing beyond Result. But Result is just the Andrews–Curtis hypothesis said a second way. The text even admits the two are equivalent (`reverse`). The proof adds only standard facts:
- **AC moves can be undone.** This is the textbook observation that AC-equivalence is an equivalence relation, so "reach the trivial presentation by forward moves" and "connected by moves in either direction" mean the same thing.
- **The case n ≥ 2 is forced.** With one generator, the only balanced presentations of the trivial group are ⟨x | x^±1⟩. With zero generators there is nothing to reduce. Both cases are trivial.
- **The hypothesis is used once, directly.** Its counterexample is plugged in as-is. Nothing new comes out of the wild assumption. Result just repeats it as "the trivial group's presentations fall into at least two AC classes."

That is a restatement, so FROM_WILD is NO and this isn't worth keeping. Everything the proof adds is folklore. The equivalence-relation framing is standard in the literature, e.g. Myasnikov's work on rank-2 balanced presentations (arXiv math/0304305) and the Wikipedia article. The rank-1 case is elementary. My search didn't find a source that states it outright, but the argument (r = x^m with m = ±1) is immediate.

Sources:
- [Andrews–Curtis conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Andrews%E2%80%93Curtis_conjecture)
- [Balanced presentations of the trivial group on two generators and the Andrews-Curtis conjecture (arXiv math/0304305)](https://arxiv.org/pdf/math/0304305)
- [arXiv math/0302080](https://arxiv.org/pdf/math/0302080)
- [The complexity of balanced presentations and the Andrews-Curtis conjecture (arXiv 1504.04187)](https://arxiv.org/pdf/1504.04187)
- [Andrews-Curtis groups (arXiv 2506.23031)](https://arxiv.org/pdf/2506.23031)
- [arXiv 2606.06122](https://arxiv.org/html/2606.06122v1)
