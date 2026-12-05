# In every class of binary structures, all but a set of members top elementary-embedding chains of any finite length

- Hypothesis: #73 Vopenka's principle ([file](../../hypotheses/073-vopenka-s-principle.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [073-in-every-class-of-binary-structures-all-but-a-set-of-members-try1.lean](073-in-every-class-of-binary-structures-all-but-a-set-of-members-try1.lean)

## Result
Fix a class S of structures with one binary relation (carriers in `Type`) and a number n. Say B is an n-top of S if there is a chain A₀ → A₁ → ... → Aₙ = B of elementary embeddings between members of S in which each two consecutive members are distinct. Then the members of S that are not n-tops form a set (they are `Small.{0}`). So in any proper class of such structures, all but set-many members are reached by arbitrarily long finite chains of proper elementary embeddings. This holds for every n at once, and S may be any class at all.

## How it follows from the hypothesis
1. Define `chainTops S n` by recursion on n. At 0 it is S. At n+1 it is the set of B ∈ S that receive an elementary embedding from some A ∈ `chainTops S n` with A ≠ B. The lemma `mem_chainTops_succ` unfolds this definition.
2. Base case: `S \ chainTops S 0 = S \ S` has no elements, so it is small (`small_of_forall_not_mem`).
3. Inductive step: assume `S \ chainTops S n` is small. Let E be the members of `chainTops S n` that are not in `chainTops S (n+1)`. Suppose E were not small. Vopenka's principle then gives distinct A, B ∈ E with A elementarily embedding into B. Since A ∈ `chainTops S n` and B ∈ S, this puts B in `chainTops S (n+1)`, which contradicts B ∈ E. So E is small.
4. Every member of `S \ chainTops S (n+1)` lies either in `S \ chainTops S n` or in E. A union of two small sets is small, and a subset of a small set is small, so `S \ chainTops S (n+1)` is small.
5. The converse also holds (`reverse`). If S is not small, the case n = 1 says `S \ chainTops S 1` is small. If S had no distinct pair with an elementary embedding, `chainTops S 1` would be empty, so S itself would be small, a contradiction. So the Result is equivalent to the Hypothesis.

## Why the hypothesis is needed
Take the case n = 1 with S not small. The Result then gives a member B outside the small exceptional set, and that B receives an elementary embedding from a different member of S. That is exactly Vopenka's principle, and step 5 proves this in Lean. Any proof of the Result would therefore prove the Hypothesis. The Hypothesis is a large-cardinal statement about the universe `Type`, and Lean's universe hierarchy does not settle it. In a model built from L with inaccessibles, there is a rigid non-small family of structures with no embeddings between distinct members, and the Result fails there.

```lean
/-- `chainTops S n`: the members of `S` at the top of a chain
`A 0 -> A 1 -> ... -> A n` of elementary embeddings between members of `S`,
consecutive members being distinct. -/
def chainTops (S : Set BinStr) : ℕ → Set BinStr
  | 0 => S
  | n + 1 => {B | B ∈ S ∧ ∃ A ∈ chainTops S n, A ≠ B ∧
      Nonempty (FirstOrder.Language.ElementaryEmbedding binLang A.carrier B.carrier)}

/-- For every class `S` and every `n`, only set-many members of `S` fail to top
such a chain of length `n`. -/
def Result : Prop :=
  ∀ (S : Set BinStr) (n : ℕ), Small.{0} ↥(S \ chainTops S n)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The Lean `Result` says that for each n, `S \ chainTops S n` is `Small.{0}`. The English says the leftover members are reached by "arbitrarily long finite chains of **proper** elementary embeddings". That overstates the Lean, which only asks for `A ≠ B` as `BinStr` terms. Two distinct terms can be isomorphic copies, and the embedding can be onto, so nothing forces the embeddings to be proper (non-surjective or non-trivial). "This holds for every n at once" is also ambiguous. It is true here only because a countable union of small sets is small, and the Lean statement fixes n first. The wording claims more than the formal statement, so this is NO.
- **From the wild part.** The submission proves `reverse` itself: the n = 1 case of `Result` gives back `Hypothesis`. So the Result is equivalent to the hypothesis. It is a restatement, not a consequence. The forward direction is a short induction: each step applies VP to the members that fail to extend the chain, and a union of two small sets is small. This is exactly the "restatement" case, so NO.
- **Novelty.** Iterating VP to get finite chains (and the "all but a set" form) is a routine consequence. It is part of the folklore of equivalent forms, alongside the versions in Friedman's "Embedding Axioms" and the ones collected on Wikipedia and nLab. I found nothing about this exact chain formulation, but it adds nothing beyond the textbook principle.
- Search: "Vopenka's principle proper class elementary embedding chains all but a set of members equivalent formulation". Sources: [Wikipedia: Vopěnka's principle](https://en.wikipedia.org/wiki/Vop%C4%9Bnka%27s_principle), [nLab: Vopěnka's principle](https://ncatlab.org/nlab/show/Vopenka's principle), [Gitman–Hamkins, arXiv 1606.03778](https://www.arxiv.org/abs/1606.03778), [arXiv 1101.2792](https://arxiv.org/pdf/1101.2792).
- **Verdict:** not worth keeping. It is the hypothesis restated, with a slightly inflated English gloss.
