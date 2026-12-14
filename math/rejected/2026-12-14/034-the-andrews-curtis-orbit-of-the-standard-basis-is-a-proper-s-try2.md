# The Andrews-Curtis orbit of the standard basis is a proper subset of the normal generating tuples

- Hypothesis: #34 Andrews-Curtis conjecture fails ([file](../../hypotheses/034-andrews-curtis-conjecture-fails.md), [Lean](../../formal/H034.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [034-the-andrews-curtis-orbit-of-the-standard-basis-is-a-proper-s-try2.lean](034-the-andrews-curtis-orbit-of-the-standard-basis-is-a-proper-s-try2.lean)

## Result
For some n, take the n-tuples of elements of the free group F_n that can be reached from the standard basis (x_1, ..., x_n) by finitely many Andrews-Curtis moves. The moves are: invert an entry, multiply one entry by another, conjugate an entry, or swap two entries. Every tuple in this orbit normally generates F_n. But some n-tuple that normally generates F_n is never reached.

So two things hold together. AC moves never leave the set of balanced presentations of the trivial group. And starting from the standard basis, they do not cover that whole set. The statement is about running the moves forwards from the trivial presentation. The hypothesis is about running them backwards, towards the trivial presentation.

## How it follows from the hypothesis
1. **Each move can be undone by moves.**
   - Inverting an entry undoes itself.
   - A swap undoes itself.
   - Conjugating by g is undone by conjugating by g⁻¹.
   - Replacing r_i by r_i r_j (with i ≠ j) is undone in three moves: invert r_j, multiply r_i by the new j-th entry, then invert r_j again.
2. **Reachability is symmetric.** By induction on the chain of moves: if s can be reached from r, then r can be reached from s.
3. **One move does not shrink the normal closure.** Let N be the normal closure of the entries of s. Every entry of r lies in N, because each entry of r is one of these:
   - an entry of s, or the inverse of one;
   - a product s_i s_j⁻¹;
   - a conjugate g⁻¹ s_i g;
   - a permuted entry of s.
4. **The orbit stays inside the presentations of the trivial group.** By induction on the chain, presenting the trivial group is preserved. The basis presents the trivial group, because the subgroup it generates is already F_n.
5. **The hypothesis gives a tuple outside the orbit.** The hypothesis gives n and a tuple r that presents the trivial group but cannot be moved to the basis. If r were in the orbit, step 2 would give a chain from r to the basis. That is a contradiction.

The converse also holds, by step 2 again. Both directions are proved below.

## Why the hypothesis is needed
Steps 1 to 4 hold unconditionally, and they only show that the orbit sits inside the set. Showing that the orbit misses some normal generating tuple is exactly as hard as the AC conjecture itself: the `reverse` theorem gets Hypothesis back from Result. If the AC conjecture is true, step 2 makes the orbit of the basis equal to the whole set of normal generating tuples for every n, and then Result is false.

```lean
/-- Tuples reachable from the standard basis by Andrews–Curtis moves. -/
def ACOrbit (n : ℕ) : Set (Fin n → FreeGroup (Fin n)) :=
  {r | Relation.ReflTransGen ACStep (fun i => FreeGroup.of i) r}

/-- For some `n`, the AC orbit of the standard basis is a proper subset of the
normally generating `n`-tuples of `F_n`. -/
def Result : Prop :=
  ∃ n : ℕ, ACOrbit n ⊆ {r | PresentsTrivial r} ∧
    ∃ r, PresentsTrivial r ∧ r ∉ ACOrbit n
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English says the AC orbit of the standard basis sits inside the normally generating n-tuples and misses at least one of them, for some n. That is exactly what `Result` says. The extra remarks (the converse, and "Result is false if AC holds") are commentary and don't add anything to the claim.
- **From the wild part.** Result is not a consequence of the hypothesis. It is the hypothesis restated. The text admits this itself, since the `reverse` theorem proves Hypothesis back from Result. The only work in the proof is standard. AC moves can be undone, so reachability is symmetric, and the moves keep the normal closure the same. With those two facts, "r cannot be moved to the basis" and "r is not in the orbit of the basis" say the same thing. This is just the textbook equivalence. It is a restatement, not a new result derived from the wild hypothesis.
- **Inclusion half.** The other part (the orbit stays inside the normally generating tuples) is unconditional and well known.
- **The source's "If true" line is wrong.** Zeeman implies AC, so a failure of AC would disprove Zeeman, as the source says. But the formalized Result doesn't touch Zeeman at all.
- **Novelty.** The literature routinely states the AC conjecture in this form: the AC graph of F_n is connected, or the AC group acts transitively on normally generating n-tuples. It also notes that AC moves are invertible and preserve normal generation.
- **Small modelling note.** The Lean allows n = 0 and n = 1. Those cases are trivial and don't change anything above.
- **Verdict.** Not worth keeping. It is a known, equivalent reformulation of the AC conjecture and nothing more.

Search: "Andrews-Curtis conjecture equivalent AC moves invertible orbit of standard basis normally generating tuples".

Sources:
- [Andrews-Curtis groups (arXiv 2506.23031)](https://arxiv.org/pdf/2506.23031)
- [On the Andrews-Curtis groups: non-finite presentability (arXiv 2305.11838)](https://arxiv.org/pdf/2305.11838)
- [Andrews-Curtis and Nielsen equivalence relations on some infinite groups (arXiv 1304.2668)](https://arxiv.org/pdf/1304.2668)
- [The Finitary Andrews-Curtis Conjecture (arXiv 1103.1295)](https://arxiv.org/pdf/1103.1295)
