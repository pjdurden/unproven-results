# The AC orbit of some balanced presentation of the trivial group never meets the AC orbit of the standard presentation

- Hypothesis: #34 Andrews-Curtis conjecture fails ([file](../../hypotheses/034-andrews-curtis-conjecture-fails.md), [Lean](../../formal/H034.lean))
- Date: 2026-11-28
- Status: REJECTED
- Lean: [034-the-ac-orbit-of-some-balanced-presentation-of-the-trivial-gr-try1.lean](034-the-ac-orbit-of-some-balanced-presentation-of-the-trivial-gr-try1.lean)

## Result
There is an `n` and a balanced presentation `r` of the trivial group, with `n` generators and `n` relators, such that no presentation reachable from `r` by Andrews–Curtis moves can be reached from the standard presentation `⟨x₁,…,xₙ ∣ x₁,…,xₙ⟩`. So the two forward AC orbits share no presentation at all. In particular, `r` itself cannot be built from the standard presentation by AC moves.

## How it follows from the hypothesis
1. Each AC move can be undone by AC moves:
   - An inversion is undone by the same inversion.
   - Conjugating by `g` is undone by conjugating by `g⁻¹`.
   - A swap is undone by the same swap.
   - The move `rᵢ ↦ rᵢ rⱼ` (with `i ≠ j`) is undone in three steps: invert `rⱼ`, multiply `rᵢ` by it, then invert `rⱼ` again. This gives `rᵢ rⱼ rⱼ⁻¹ = rᵢ` and returns `rⱼ` to itself. (Lemmas `step_inv`, `step_mul`, `step_symm`.)
2. By induction on the length of a move sequence, AC reachability is symmetric: if `a` reaches `b`, then `b` reaches `a` (`rtg_symm`).
3. The hypothesis gives `n` and `r` that present the trivial group, where `r` does not reach the standard presentation `T`.
4. Suppose `r` reaches some `s` and `T` reaches `s`. By step 2, `s` reaches `T`. Chaining the two sequences, `r` reaches `T`, which contradicts step 3. So the two orbits are disjoint (`main`).
5. Conversely, if the Result holds, take `s = r`: `T` does not reach `r`, so by step 2 `r` does not reach `T`. This is the hypothesis again (`reverse`).

## Why the hypothesis is needed
The Result says that some trivial-group presentation lies outside the AC class of the standard one. That is a counterexample to the Andrews–Curtis conjecture, and `reverse` proves that the Result gives back the hypothesis. A proof of the Result without the hypothesis would therefore settle the open Andrews–Curtis problem.

```lean
/-- Some balanced presentation of the trivial group has a forward AC orbit disjoint from
the forward AC orbit of the standard presentation `⟨x₁,…,xₙ ∣ x₁,…,xₙ⟩`. -/
def Result : Prop :=
  ∃ n : ℕ, ∃ r : Fin n → FreeGroup (Fin n),
    PresentsTrivial r ∧
    ∀ s : Fin n → FreeGroup (Fin n), Relation.ReflTransGen ACStep r s →
      ¬ Relation.ReflTransGen ACStep (fun i => FreeGroup.of i) s
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match:** The English claim says the same thing as `Result`. It says some `n` and some `r` present the trivial group, and no `s` can be reached both from `r` and from the standard presentation. Its "in particular" (`r` itself cannot be reached from the standard presentation) follows by taking `s = r`. The English adds nothing beyond `Result`.
- **From wild: NO.** This is a restatement of the hypothesis. The write-up proves `reverse`, which gets the Hypothesis back from `Result`, so the two are logically equivalent. The only link between them is that AC moves can be undone, which makes AC reachability symmetric. That fact is elementary, and the literature calls the relation "clearly an equivalence relation." The step from "r does not reach T" to "the two forward orbits are disjoint" is basic bookkeeping about equivalence classes. `Result` is just the AC conjecture failing, stated in different words. It contains no new mathematics.
- **Modelling checks (no problems found):**
  - `ACStep` only allows right multiplication `rᵢ ↦ rᵢ rⱼ`. With inversion and conjugation available, that generates the usual AC moves.
  - Allowing conjugation by any element of the free group is standard.
  - The `n = 0` case is harmless: the empty tuple already equals the standard presentation.
- **Novelty: KNOWN.** That AC equivalence is an equivalence relation is standard. My search ("Andrews-Curtis moves invertible AC equivalence is an equivalence relation") turned this up:
  - Myasnikov et al. call it "Clearly, ~_S is an equivalence relation" ([arXiv:1304.2668](https://arxiv.org/pdf/1304.2668)).
  - Borovik–Lubotzky–Myasnikov say the same ([arXiv:math/0302080](https://arxiv.org/abs/math/0302080)).
  - Background: the [Finitary AC paper](https://arxiv.org/pdf/1103.1295) and [Wikipedia](https://en.wikipedia.org/wiki/Andrews%E2%80%93Curtis_conjecture).
- **Verdict:** Don't keep it. It's the hypothesis restated through a well-known symmetry lemma.
