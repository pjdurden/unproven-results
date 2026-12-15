# A presentation of the trivial group in which Andrews-Curtis moves never let any proper block of relators eliminate generators

- Hypothesis: #34 Andrews-Curtis conjecture fails ([file](../../hypotheses/034-andrews-curtis-conjecture-fails.md), [Lean](../../formal/H034.lean))
- Date: 2026-12-15
- Status: PROVED IN LEAN from the hypothesis (no extra axioms); proof attempts without the hypothesis failed (evidence, not proof); Lean also proves the converse, so result and hypothesis are equivalent; not reviewed by a human
- Lean: [034-a-presentation-of-the-trivial-group-in-which-andrews-curtis.lean](034-a-presentation-of-the-trivial-group-in-which-andrews-curtis.lean)

## Result

Assume nothing beyond the hypothesis. Then there are n ≥ 2 and a balanced presentation ⟨x₁,…,xₙ ∣ r₁,…,rₙ⟩ of the trivial group with the following property. Take any presentation s reached from r by finitely many Andrews-Curtis moves, and any k with 0 < k < n. Then no k of the relators of s amount to solving for k generators in terms of the others.

"Amount to solving" means this: for some set J of k generators and some words w_j in the generators outside J, the k chosen relators have the same normal closure as the k equations x_j = w_j (j in J).

The case k = 1 already says something concrete. In no reachable presentation does a relator contain some generator exactly once, counting x and x⁻¹ together. If a relator is u·x_j·v with u, v free of x_j, its normal closure is that of the equation x_j = (vu)⁻¹. The case x_j⁻¹ follows by inverting the relator.

The hypothesis only says that one particular endpoint, the trivial presentation, is missed. The result says that no partial simplification of this kind ever becomes available, for any block size and along any sequence of moves.

## How it follows from the hypothesis

1. **Minimal counterexample.** Choose the least n for which some r presents the trivial group but does not reduce to the trivial presentation. In every smaller rank, all balanced presentations of the trivial group reduce. (`main`, `use_min`, `transport`)
2. **n ≥ 2.** In rank 0 there is nothing to prove. In rank 1 the relator is x^k, and mapping to ℤ forces k = ±1. (`small`)
3. **Absorption.** An entry may be multiplied by any element of the normal closure of the other entries. The elements that can be absorbed form a normal subgroup containing those entries. (`absorb`, `absorb_all`)
4. **Lifting.** Moves performed on the images of some of the relators under a surjection lift to moves on the original tuple, leaving the other relators fixed. (`lift_reach`)
5. **First descent.** Suppose a reachable s has a block I of k relators that solves for the generators in J, with 0 < k < n.
   - Killing the block I gives a retraction onto the free group on the n − k generators outside J.
   - The other n − k relators present the trivial group there, so by minimality they reduce to generators.
   - Lift these moves and absorb the errors into block I. Now s reaches a tuple consisting of block I and the generators outside J. (`step`, used in `descent`)
6. **Second descent.** Kill the generators outside J instead.
   - Block I becomes a balanced presentation of the trivial group on k < n generators, so by minimality it also reduces to generators.
   - Lift again, and absorb the errors into the generators outside J. (`step` again)
7. **Contradiction.** The tuple is now a permutation of x₁,…,xₙ, and swaps put it in order. So r reduces to the trivial presentation, contrary to its choice. (`reach_perm`, `descent`, `main`)

## Why the hypothesis is needed

If every balanced presentation of the trivial group reduced to ⟨x₁,…,xₙ ∣ x₁,…,xₙ⟩, the result would be false. The trivial presentation is then always reachable, and its single relator x₁ solves for the generator x₁, which is a proper block because n ≥ 2. So the result cannot be proved without settling the Andrews-Curtis conjecture negatively. The theorem `reverse` records this.

The two statements are therefore logically equivalent, but the same r need not serve for both. An arbitrary counterexample may allow eliminations. The proof has to pass to one of minimal rank and use minimality twice, in the complementary ranks n − k and k.

```lean
/-- The relators `s i` with `i ∈ I` amount to solving for the generators in `J`: there are
as many of them as elements of `J`, and for some words `w j` in the generators outside `J`
they have the same normal closure as the equations `x_j = w_j`, `j ∈ J`. -/
def Eliminates {n : ℕ} (s : Fin n → FreeGroup (Fin n)) (I J : Finset (Fin n)) : Prop :=
  I.card = J.card ∧ ∃ w : Fin n → FreeGroup (Fin n),
    (∀ j ∈ J, w j ∈ Subgroup.closure
      {g : FreeGroup (Fin n) | ∃ k, k ∉ J ∧ g = FreeGroup.of k}) ∧
    Subgroup.normalClosure (s '' (I : Set (Fin n))) =
      Subgroup.normalClosure
        {g : FreeGroup (Fin n) | ∃ j, j ∈ J ∧ g = (w j)⁻¹ * FreeGroup.of j}

/-- Some balanced presentation of the trivial group on at least two generators is such that,
after any Andrews-Curtis moves, no nonempty proper block of relators eliminates
equally many generators. -/
def Result : Prop :=
  ∃ n : ℕ, 2 ≤ n ∧ ∃ r : Fin n → FreeGroup (Fin n), PresentsTrivial r ∧
    ∀ s : Fin n → FreeGroup (Fin n), Relation.ReflTransGen ACStep r s →
      ∀ I J : Finset (Fin n), J.Nonempty → J ≠ Finset.univ → ¬ Eliminates s I J
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: NOT FOUND
NOTES:

**MATCH**
- **Quantifiers:** they agree. Lean has n ≥ 2, one fixed r, every s reachable from r, and all I, J with J nonempty and proper. `I.card = J.card` then gives exactly 0 < k < n.
- **"Amount to solving":** the English gives the Lean definition, namely equal normal closures with each w_j in the subgroup generated by the generators outside J.
- **Repeated relators:** I is a set of indices and `s '' I` is an image. Repeats do not change the normal closure, so this is harmless.
- **The k = 1 gloss is correct:** u·x_j·v is conjugate to (vu)·x_j, which is w⁻¹x_j with w = (vu)⁻¹. J = {j} is proper because n ≥ 2.
- **Equivalence remark is correct:** if r reduced to the trivial presentation, I = J = {1} with w = 1 would be an elimination. The text also says openly that the same r need not serve both statements.
- **Scope:** the moves are unstabilized in both the hypothesis and the result. The English does not claim anything about the stable conjecture.

**FROM_WILD**
- **Not provable from known mathematics:** Result implies Hypothesis by the short argument above, so an unconditional proof would refute Andrews-Curtis.
- **Not a modelling artefact:** ranks 0 and 1 are excluded, and neither `Eliminates` nor `PresentsTrivial` is vacuous.
- **Restatement objection (the strongest one):** the two statements are logically equivalent. I do not count this as a restatement, because the forward direction has real content:
  - An arbitrary counterexample may allow eliminations, so the witness has to change to one of minimal rank.
  - Minimality is then used twice, in ranks n − k and k, together with lifting and absorption.
  - The conclusion is a structural property of the whole reachable class, not just the missing of one endpoint.
- **Caveat on depth:** this is a minimal-counterexample reduction with standard tools. It is modest and gives no new evidence on whether the conjecture fails.

**NOVELTY**
- **Searches:** I ran five, covering minimal-rank counterexamples, generator elimination, primitive relators, x = w substitution without stabilization, irreducible presentations and recalcitrance, and lifting of moves. None returned the block statement for all 0 < k < n, or the minimal-rank argument.
- **Closest known facts** (from search summaries; I did not trace each one to a specific paper):
  - In rank 2, if one relator is primitive, the presentation is AC-equivalent to the standard one. This essentially covers the result when the minimal rank is 2.
  - In rank n, it is enough to reach a presentation in which n − 1 relators form part of a basis. This is close to the k = n − 1 case.
- **What looks new:** intermediate block sizes, the normal-closure form of elimination, and the single statement for all k. A specialist might call it folklore.
- **Limits of the search:** I tried to open math/0302080 and 2506.23031, but the PDF text was unreadable. I saw only a search summary of Burns's "Recalcitrance in groups". NOT FOUND therefore means not found in searches, not that the literature was read in full.
- **URLs:**
  - https://arxiv.org/pdf/math/0304305
  - https://arxiv.org/pdf/math/0302080
  - https://web.stevens.edu/algebraic/alexeim/Publications/AC%20Conjecture/ac1.pdf
  - https://arxiv.org/pdf/math/0110246
  - https://arxiv.org/pdf/2506.23031
  - https://arxiv.org/pdf/1504.04187
  - https://arxiv.org/pdf/1806.11493
  - https://arxiv.org/pdf/2607.23611
  - https://www.cambridge.org/core/journals/bulletin-of-the-australian-mathematical-society/article/recalcitrance-in-groups/DDB5C47CFEA39D8F83599D583909235E
  - https://en.wikipedia.org/wiki/Andrews%E2%80%93Curtis_conjecture

**Verdict:** worth keeping as a modest structural result. Cite the rank-2 primitive-relator fact and the n − 1 relators criterion as prior art.
