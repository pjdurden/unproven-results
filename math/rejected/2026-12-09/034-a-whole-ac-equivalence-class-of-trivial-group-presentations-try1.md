# A whole AC-equivalence class of trivial-group presentations is separated from the standard presentation

- Hypothesis: #34 Andrews-Curtis conjecture fails ([file](../../hypotheses/034-andrews-curtis-conjecture-fails.md), [Lean](../../formal/H034.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [034-a-whole-ac-equivalence-class-of-trivial-group-presentations-try1.lean](034-a-whole-ac-equivalence-class-of-trivial-group-presentations-try1.lean)

## Result
For some n there is a balanced presentation r of the trivial group (n generators, n relators) with the following property. Every presentation s that can be reached from r by finitely many Andrews-Curtis moves:
1. still presents the trivial group,
2. cannot be turned into the standard presentation ⟨x₁,…,xₙ ∣ x₁,…,xₙ⟩ by AC moves, and
3. cannot be produced from the standard presentation by AC moves.

So there is an entire class of trivial-group presentations, closed under AC moves in both directions, that never meets the standard presentation. The hypothesis only gives one presentation and only rules out one direction of reachability.

## How it follows from the hypothesis
1. **Each single AC move can be undone by AC moves** (`step_rev`).
   - Inverting a relator twice gives it back.
   - Conjugating by g is undone by conjugating by g⁻¹.
   - A swap undoes itself.
   - Replacing rᵢ by rᵢrⱼ (with i ≠ j) is undone in three moves (`mul_step_rev`): invert rⱼ, multiply rᵢrⱼ by rⱼ⁻¹ to get rᵢ back, then invert rⱼ⁻¹ again.
2. **AC-reachability is symmetric** (`rtg_rev`). Induct on the chain of moves and reverse each step using step 1.
3. **One move cannot make the normal closure bigger** (`step_le`). After a move, each new relator is an inverse, a product, a conjugate or a renumbering of old relators. So each new relator lies in the normal closure of the old ones.
4. **The same holds along any chain of moves** (`rtg_le`). If s is reachable from r, then the normal closure of s's relators is contained in the normal closure of r's relators.
5. **Main proof.** Take the counterexample r from the hypothesis and any s reachable from r.
   - By step 2, r is also reachable from s. Step 4 then puts the normal closure of r, which is the whole free group, inside the normal closure of s. So s presents the trivial group.
   - If s could reach the standard presentation, joining the chains r → s → standard would contradict the hypothesis.
   - If the standard presentation could reach s, step 2 would give s → standard, which is the previous case.
6. **Converse** (`reverse`). Taking s = r (zero moves) gives back the hypothesis, so the Result is equivalent to it.

## Why the hypothesis is needed
The Result says there exists a balanced presentation of the trivial group that is not AC-equivalent to the standard one. If the Andrews-Curtis conjecture holds, every such presentation reaches the standard one, so clause 2 fails for s = r. The proven converse (`reverse`) makes this precise: the Result implies the Hypothesis. Proving the Result outright would therefore settle the Andrews-Curtis conjecture as false. What the derivation adds is the invertibility of AC moves and the invariance of the normal closure. Together these spread the single counterexample into a two-sided, move-closed class.

```lean
/-- The standard presentation `⟨x₁,…,xₙ ∣ x₁,…,xₙ⟩`, given by its list of relators. -/
def stdPres (n : ℕ) : Fin n → FreeGroup (Fin n) := fun i => FreeGroup.of i

def Result : Prop :=
  ∃ n : ℕ, ∃ r : Fin n → FreeGroup (Fin n),
    PresentsTrivial r ∧
    ∀ s : Fin n → FreeGroup (Fin n), Relation.ReflTransGen ACStep r s →
      PresentsTrivial s ∧
      ¬ Relation.ReflTransGen ACStep s (fun i => FreeGroup.of i) ∧
      ¬ Relation.ReflTransGen ACStep (fun i => FreeGroup.of i) s
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: The English matches the Lean statement. Each of the three clauses (presents the trivial group, cannot reach the standard presentation, cannot be reached from it) is in Result, and the English claims nothing beyond them. Calling it a "class closed under AC moves in both directions" is a fair reading once you know the moves can be undone. One side note: the hypothesis says "If true: the Zeeman conjecture is false, since it implies Andrews–Curtis." The direction is right (Zeeman ⇒ AC, so AC failing ⇒ Zeeman failing), but Result never uses it.

FROM_WILD is NO. The writeup itself proves the converse (`reverse`, taking s = r), so Result is equivalent to Hypothesis. It is a restatement, not a consequence. The only work added is two standard facts:
- AC moves can be undone, so AC-equivalence is an equivalence relation. This is part of the textbook definition.
- AC moves keep the normal closure the same. This is immediate: each new relator is an inverse, product, conjugate or relabelling of old relators.

With those two facts, "one presentation that cannot reach the standard one" becomes "its whole equivalence class avoids the standard one". That is just what an equivalence class is. The hypothesis is used whole; nothing new comes from it. This is not worth keeping.

NOVELTY is KNOWN. The literature routinely treats AC moves as invertible and talks about "AC-equivalence" classes. The group-theoretic form of the conjecture is stated as "normal closure of Y = F ⇔ Y ~_AC X" (Myasnikov–Myasnikov–Shpilrain). Invariance of the normal closure is not spelled out in the search snippets because it is too basic to state. The search was "Andrews-Curtis moves equivalence relation invertible normal closure preserved balanced presentation".

Sources:
- [On the Andrews–Curtis equivalence (arXiv math/0302080)](https://arxiv.org/abs/math/0302080)
- [Conjugacy search problem and the Andrews–Curtis conjecture (arXiv 1609.00325)](https://arxiv.org/pdf/1609.00325)
- [Myasnikov, AC conjecture notes (Stevens)](https://web.stevens.edu/algebraic/alexeim/Publications/AC%20Conjecture/ac1.pdf)
- [Wikipedia: Andrews–Curtis conjecture](https://en.wikipedia.org/wiki/Andrews%E2%80%93Curtis_conjecture)
