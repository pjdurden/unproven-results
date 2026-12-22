# A presentation of the trivial group in which Andrews-Curtis moves never let any proper block of relators eliminate generators

- Hypothesis: #34 Andrews-Curtis conjecture fails ([file](../../hypotheses/034-andrews-curtis-conjecture-fails.md), [Lean](../../formal/H034.lean))
- Date: 2026-12-15
- Status: PROVED IN LEAN from the hypothesis (no extra axioms); proof attempts without the hypothesis failed (evidence, not proof); Lean also proves the converse, so result and hypothesis are equivalent; not reviewed by a human; rebuilt and re-read at 9pm
- Lean: [034-a-presentation-of-the-trivial-group-in-which-andrews-curtis.lean](034-a-presentation-of-the-trivial-group-in-which-andrews-curtis.lean)
- Paper (preprint): [034-a-presentation-of-the-trivial-group-in-which-andrews-curtis.pdf](034-a-presentation-of-the-trivial-group-in-which-andrews-curtis.pdf) ([LaTeX source](034-a-presentation-of-the-trivial-group-in-which-andrews-curtis.tex)), DOI [10.5281/zenodo.25542671](https://doi.org/10.5281/zenodo.25542671)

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

## 9pm verification (clean Lean rebuild + separate agent)
Clean rebuild, axiom gate and kernel replay passed.

Blind reading:
I'm answering from the text alone and have not compiled it.

## Status of the code

The snippet contains five `def`s and no theorem. It **proves nothing and asserts nothing as true**. In particular, it doesn't state `Hypothesis → Result`. `Hypothesis` and `Result` are just names for propositions.

Throughout, F_n is the free group on x_0, …, x_{n−1}, indexed by `Fin n` (the docstring writes x₁, …, xₙ). A "relator list" is any function r : Fin n → F_n. Entries may be trivial, repeated, or not reduced cyclically.

## `ACStep r s`

For the same n on both sides, s is obtained from r in at least one of these ways:

1. **Invert:** for some i, s_i = r_i⁻¹, and all other entries are unchanged.
2. **Multiply:** for some i ≠ j, s_i = r_i r_j, and all other entries are unchanged. This is right multiplication only, by r_j itself rather than its inverse. The *indices* must differ, but the elements may be equal, so r_i may become r_i².
3. **Conjugate:** for some i and some g ∈ F_n, s_i = g r_i g⁻¹, and all other entries are unchanged.
4. **Swap:** for some i, j, entries i and j are exchanged. Here i = j is allowed and gives s = r.

Edge cases:
- For n ≥ 1, every r steps to itself (swap with i = j, or conjugate with g = 1).
- For n = 0, no step exists, because every clause needs an index.
- For n = 1, the multiply clause is impossible.
- There is **no stabilization move**: n never changes, so no generator/relator pair can be added or removed.
- Left multiplication, multiplication by inverses, and undoing a move all take several steps. Multi-step reachability is therefore symmetric. The docstring's claim that swaps are redundant is correct for reachability, not for single steps.

## `PresentsTrivial r`

The smallest normal subgroup of F_n containing every r_i is all of F_n.

- **n = 0:** true for the unique empty list, since F_0 is trivial.
- **n = 1:** true exactly when r_0 = x_0 or r_0 = x_0⁻¹.

## `Hypothesis`

There exist a natural number n and a relator list r in F_n such that r presents the trivial group, and no finite sequence of zero or more AC steps takes r to exactly (x_0, …, x_{n−1}).

- The target is that exact tuple, in order. This costs nothing, because swaps and inversions are available.
- n = 0 and n = 1 are allowed but can't be witnesses. For n = 0, r already equals the target. For n = 1, at most one inversion is needed. Any witness therefore has n ≥ 2.
- This is the negation of the **unstabilized** Andrews–Curtis conjecture, which is an open problem. It is not the negation of the stable version.

## `Eliminates s I J`

I is a finite set of relator indices and J is a finite set of generator indices. The definition says that |I| = |J|, and that there is a w : Fin n → F_n such that:

- for every j ∈ J, w_j lies in the subgroup generated by the x_k with k ∉ J; and
- the normal closure in F_n of {s_i : i ∈ I} **equals** the normal closure in F_n of {w_j⁻¹ x_j : j ∈ J}.

What this does and doesn't say:
- Only the normal closures must agree. It does not say that any s_i has the form w_j⁻¹x_j, that the s_i are matched with the j's, or that AC moves convert one set into the other.
- I and J need not be the same set or be related beyond having equal size.
- w_j for j ∉ J is unconstrained and unused.
- No w_j may involve any generator in J, so the system is fully solved, not triangular.
- |I| counts indices, not distinct relators. This creates no loophole: if two relators in I coincide or one is trivial, the equality of normal closures fails, by comparing ranks of abelianized quotients.
- It does not require s to present the trivial group.

Degenerate cases:
- **J = ∅:** this forces I = ∅. Both normal closures are trivial, so `Eliminates s ∅ ∅` is **always true**.
- **J = everything:** this forces I = everything and w_j = 1 for all j. The statement then becomes exactly `PresentsTrivial s`.
- **|I| ≠ |J|:** false.

## `Result`

There exist n ≥ 2 and a relator list r in F_n presenting the trivial group such that the following holds. For **every** s reachable from r by zero or more AC steps, **every** I, and **every** J that is neither empty nor all of `Fin n`, `Eliminates s I J` is false.

Unfolded: for all such s, I, J with |I| = |J|, and every choice of words w_j (j ∈ J) in the generators outside J, the normal closure of {s_i : i ∈ I} differs from that of {w_j⁻¹x_j : j ∈ J}.

- s = r is included (zero steps), so r itself must have the property.
- "Nonempty" and "proper" are imposed only on J. If |I| ≠ |J| the claim holds trivially, so the only cases with content have 0 < |I| = |J| < n. This matches the docstring's "nonempty proper block of relators".
- Excluding J = ∅ and J = everything is essential. `Eliminates` holds for I = J = ∅ always, and for I = J = everything at every reachable s, since AC moves preserve the normal closure. Without either exclusion, `Result` would be false.
- `2 ≤ n` is also essential. For n = 0 or 1 there is no nonempty proper J, so the final condition would be vacuous and `Result` would be trivially true (for example n = 1, r = (x_0)). For n ≥ 2 it is not vacuous.
- The same r must work for all s, I, J. Nothing is claimed about every n, or about every counterexample to the conjecture.

## Relation between the two propositions (not stated in the code)

They are mathematically **equivalent**:

- **`Result → Hypothesis`, with the same r:** if r could reach (x_0, …, x_{n−1}), take that as s, with I = J = {0} and w_0 = 1. Then `Eliminates` holds and J is proper because n ≥ 2, a contradiction.
- **`Hypothesis → Result`:** take a counterexample r with n minimal, and suppose some reachable s has `Eliminates s I J` with J nonempty and proper.
  1. Substituting x_j = w_j turns the relators outside I into a presentation of the trivial group on n − |J| generators. By minimality it is AC-trivial.
  2. Lift those moves and correct by products of conjugates of the relators in I. The relators outside I become exactly the x_k with k ∉ J.
  3. Use these to delete every x_k with k ∉ J from the relators in I. That leaves a presentation of the trivial group on |J| < n generators, again AC-trivial by minimality.
  4. So r reaches the trivial presentation, a contradiction.

So `Result` is a reformulation of the conjecture's failure, with the same open status. It is not a weaker consequence.

## Junk values

There is no division, natural subtraction, or default value anywhere. The only unconstrained data are the unused w_j for j ∉ J. The only empty-type case is n = 0, which is harmless in `Hypothesis` and excluded in `Result`.

**Verdict:** I found no mismatch between the docstrings and the code that changes the meaning. The main points a reader could miss are that nothing is proved, that stabilization is absent, and that `Eliminates` compares only normal closures.

Referee:
MATCH: YES
FROM_WILD: YES
NOVELTY: NOT FOUND

NOTES:

**MATCH.**
- The English has the same quantifiers as `Result`: some n ≥ 2, some r presenting the trivial group, every s reachable from r, and every block with 0 < k < n.
- In Lean, "nonempty" and "proper" are imposed only on J. Since `Eliminates` requires |I| = |J|, this is the same condition.
- "Amount to solving" is explicitly defined in the English as equality of normal closures, with each w_j a word in the generators outside J. That is what `Eliminates` says.
- The k = 1 remark is a correct consequence: the relator u·x_j·v is conjugate to (vu)·x_j, which gives x_j = (vu)⁻¹.
- The title is looser than the theorem. Read alone, "eliminate generators" could suggest something broader, but the body fixes the meaning.
- The English also mentions a theorem `reverse`, which was not in the Lean I was shown. I did not count it as part of `Result`.

**FROM_WILD.**
- `Result` implies `Hypothesis` with the same r. If r reached (x₁,…,xₙ), then I = J = {1} with w = 1 would be a forbidden elimination. So `Result` cannot follow from known mathematics unless Andrews-Curtis is already refuted.
- The bounds n ≥ 2, J nonempty and J ≠ everything rule out the vacuous cases, so the modelling does not supply the conclusion.
- The strongest objection is that the two statements are logically equivalent, so this might be a restatement. I reject it, though this is the closest call here:
  - The hypothesis says one endpoint is missed. The result excludes every partial elimination along every sequence of moves.
  - An arbitrary counterexample r need not have this property. The proof must pass to minimal rank and use minimality in both ranks n − k and k, with lifting and absorption in between.
- The mathematical depth is modest. It is a "minimal counterexample is irreducible" argument, with no new route to settling the conjecture.
- In rank 2 the gain is smaller still. Rank 1 is trivially fine, so every rank-2 counterexample already has the property, and that case is close to known facts (below).

**NOVELTY.** I ran five searches, covering:
- minimal-rank counterexamples and relators containing a generator exactly once
- equivalent formulations using primitive elements and normal closures
- irreducible counterexamples, proper subsets of relators, and lifting moves from quotients
- primitive relators and reduction to lower rank
- minimal counterexamples in terms of sub-presentations and 3-deformations

None returned this statement, for general blocks or for minimal-rank counterexamples. The nearest results, as reported in search summaries rather than checked in the papers, were:
- **Primitive relator in rank 2:** if one relator of a two-generator presentation of the trivial group is primitive, the presentation is AC-equivalent to the standard one. This is essentially the contrapositive of the n = 2 case. The summary attributed it to Myasnikov's work: https://web.stevens.edu/algebraic/alexeim/Publications/AC%20Conjecture/ac1.pdf and https://arxiv.org/html/math.GR/0304305
- **Rank n criterion:** it suffices to reach a presentation where n − 1 relators form part of a basis of F_n. This is close to the k = n − 1 case: https://arxiv.org/pdf/math/0304306
- **Other equivalent forms:** Ivanov's version with cyclic permutations replacing conjugations is a different statement: https://arxiv.org/abs/1606.08196

Limits of the search:
- I tried to read https://arxiv.org/pdf/math/0302080 for elimination or rank-induction lemmas, but the PDF text could not be extracted.
- Older literature on 3-deformations of 2-complexes was not checked directly. A specialist could regard the statement as folklore, so NOT FOUND means only that these searches did not find it.

**Verdict:** worth keeping, as a modest structural result. It should cite the primitive-relator and n − 1 criteria as the known special cases.
