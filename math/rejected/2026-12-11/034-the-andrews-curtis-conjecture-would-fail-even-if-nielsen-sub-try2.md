# The Andrews-Curtis conjecture would fail even if Nielsen substitutions of generators are added as moves

- Hypothesis: #34 Andrews-Curtis conjecture fails ([file](../../hypotheses/034-andrews-curtis-conjecture-fails.md), [Lean](../../formal/H034.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [034-the-andrews-curtis-conjecture-would-fail-even-if-nielsen-sub-try2.lean](034-the-andrews-curtis-conjecture-would-fail-even-if-nielsen-sub-try2.lean)

## Result
Add three elementary Nielsen substitutions to the Andrews-Curtis moves. Each one applies an automorphism of the free group to all relators at once:
- invert a generator, x_i ↦ x_i⁻¹;
- multiply one generator by a different one, x_i ↦ x_i x_j with i ≠ j;
- swap two generators, x_i ↔ x_j.

The Result says that even with these extra moves, some balanced presentation of the trivial group cannot be reduced to the trivial presentation ⟨x₁,…,xₙ ∣ x₁,…,xₙ⟩. So adding these substitutions does not rescue the conjecture: every counterexample to the plain conjecture is also a counterexample to the extended one.

## How it follows from the hypothesis
1. **Endomorphisms carry AC steps to AC steps.** Take any endomorphism φ of the free group and apply it to every relator. Inverting a relator becomes inverting a relator. Multiplying r_i by r_j (i ≠ j) becomes multiplying φ(r_i) by φ(r_j). Conjugating by g becomes conjugating by φ(g). A swap stays a swap.
2. **The same holds for chains of moves.** By induction on the chain, if r reaches s by AC moves, then φ∘r reaches φ∘s by AC moves.
3. **Each Nielsen step can be undone with a short AC chain.** For each Nielsen step r → s there is an endomorphism ψ such that ψ∘s = r, and ψ applied to the generators reaches the trivial presentation in one AC move.
   - Inversion: ψ is the inversion itself, and one relator inversion finishes.
   - Swap: ψ is the swap itself, and one relator swap finishes.
   - x_i ↦ x_i x_j: ψ is x_i ↦ x_i x_j⁻¹. Multiplying slot i by slot j turns x_i x_j⁻¹ back into x_i.
4. **Extended reachability implies plain reachability.** Induct backwards along an extended chain that ends at the trivial presentation. An AC step is kept as it is. For a Nielsen step r → s, step 2 turns the AC chain s →* triv into an AC chain from ψ∘s = r to ψ∘triv, and step 3 ends that chain at triv.
5. **Conclusion.** The hypothesis gives a presentation r of the trivial group that AC moves cannot reduce to the trivial presentation. By step 4, the extended moves cannot reduce it either.

## Why the hypothesis is needed
The extended move set contains every AC move, so the Result implies the Hypothesis directly. This is the `reverse` theorem below, which shows the two statements are equivalent. A direct proof of the Result would therefore disprove the Andrews-Curtis conjecture, which is open. The new mathematical content is the transfer argument in steps 1 to 4, which shows that Nielsen substitutions add no reducing power.

```lean
/-- Generator inversion `x_i ↦ x_i⁻¹`, as an endomorphism of the free group. -/
def nielsenInv {n : ℕ} (i : Fin n) : FreeGroup (Fin n) →* FreeGroup (Fin n) :=
  FreeGroup.lift (Function.update (FreeGroup.of : Fin n → FreeGroup (Fin n)) i
    (FreeGroup.of i)⁻¹)

/-- Generator multiplication `x_i ↦ x_i x_j`. -/
def nielsenMul {n : ℕ} (i j : Fin n) : FreeGroup (Fin n) →* FreeGroup (Fin n) :=
  FreeGroup.lift (Function.update (FreeGroup.of : Fin n → FreeGroup (Fin n)) i
    (FreeGroup.of i * FreeGroup.of j))

/-- Generator swap `x_i ↔ x_j`. -/
def nielsenSwap {n : ℕ} (i j : Fin n) : FreeGroup (Fin n) →* FreeGroup (Fin n) :=
  FreeGroup.lift (fun k => FreeGroup.of (Equiv.swap i j k))

/-- One elementary Nielsen substitution applied simultaneously to all relators. -/
def NielsenStep {n : ℕ} (r s : Fin n → FreeGroup (Fin n)) : Prop :=
  (∃ i, s = fun k => nielsenInv i (r k)) ∨
  (∃ i j, i ≠ j ∧ s = fun k => nielsenMul i j (r k)) ∨
  (∃ i j, s = fun k => nielsenSwap i j (r k))

/-- Andrews–Curtis moves extended by elementary Nielsen substitutions of generators. -/
def ExtACStep {n : ℕ} (r s : Fin n → FreeGroup (Fin n)) : Prop :=
  ACStep r s ∨ NielsenStep r s

/-- Some balanced presentation of the trivial group cannot be reduced to the trivial
presentation even by AC moves together with Nielsen substitutions of the generators. -/
def Result : Prop :=
  ∃ n : ℕ, ∃ r : Fin n → FreeGroup (Fin n),
    PresentsTrivial r ∧ ¬ Relation.ReflTransGen ExtACStep r (fun i => FreeGroup.of i)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English describes Result accurately. The extended move set is the AC moves plus the three elementary Nielsen substitutions applied to all relators at once (inversion, x_i ↦ x_i x_j with i ≠ j, and swap). Result says some balanced presentation of the trivial group still cannot be reduced to the trivial presentation with that set. The English also says every counterexample to the plain conjecture is one for the extended version, which is the forward direction proved here. It does not overclaim.
- **FROM_WILD.** The answer is NO because Result is the Hypothesis restated. The submission's own `reverse` theorem shows the two statements are equivalent. The only new content is the transfer lemma: Aut(F_n) acting on relators adds no reducing power to AC moves. That lemma is unconditional, already known, and does not use the open part of the conjecture. So the "consequence" is just the open conjecture with an extra layer of known folklore. Nothing new follows from assuming Andrews-Curtis fails.
- **NOVELTY.** The equivalence is a known lemma. If one tuple can be turned into another using AC moves and automorphisms, AC moves alone already suffice. It appears in Myasnikov–Ushakov, "Conjugacy search problem and the Andrews–Curtis conjecture." Myasnikov's genetic-algorithm work on AC uses automorphism moves on the same basis. The literature commonly treats AC classes as invariant under Aut(F_n).
- **Searches.** "Andrews-Curtis moves automorphisms of free group Nielsen transformations generators equivalent AC-equivalence." I only read the search snippets, not the full texts. Sources:
  - [Myasnikov–Ushakov, arXiv:1609.00325](https://arxiv.org/pdf/1609.00325)
  - [ar5iv version](https://ar5iv.labs.arxiv.org/html/1609.00325)
  - [AC and Nielsen equivalence, arXiv:1304.2668](https://arxiv.org/pdf/1304.2668)
  - [Andrews-Curtis groups, arXiv:2506.23031](https://arxiv.org/pdf/2506.23031)
  - [Wikipedia: Andrews–Curtis conjecture](https://en.wikipedia.org/wiki/Andrews%E2%80%93Curtis_conjecture)
- **Verdict.** It's a correct but trivial reformulation. Not worth keeping.
