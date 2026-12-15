# One empty relator can change Andrews-Curtis equivalence for presentations of the trivial group

- Hypothesis: #34 Andrews-Curtis conjecture fails ([file](../../hypotheses/034-andrews-curtis-conjecture-fails.md), [Lean](../../formal/H034.lean))
- Date: 2026-12-15
- Status: REJECTED
- Lean: [034-one-empty-relator-can-change-andrews-curtis-equivalence-for-try1.lean](034-one-empty-relator-can-change-andrews-curtis-equivalence-for-try1.lean)

## Result

Allow the Andrews-Curtis moves (invert a relator, multiply it by a different one, conjugate it, swap two) on any finite list of relators, not only balanced lists. Write (r, 1^k) for a list r followed by k empty relators.

There are numbers n and k with k < n, and a balanced presentation r of the trivial group on n generators, such that:

- (r, 1^k) cannot be moved to the standard list (x₁,…,xₙ, 1^k).
- (r, 1^(k+1)) can be moved to (x₁,…,xₙ, 1^(k+1)).

So cancellation of empty relators fails. Two presentations of the trivial group, with the same generators and the same number of relators, are inequivalent, yet become equivalent once the same empty relator is added to both. An empty relator carries no group-theoretic information. In the presentation complex, adding one amounts to wedging on a 2-sphere.

## How it follows from the hypothesis

1. Fix all relators except the i-th. Call g absorbable if the i-th relator a can be moved to a·g for every a, with all other relators unchanged at the end. The absorbable elements form a normal subgroup:
   - Products are handled by chaining.
   - For inverses, use a → a⁻¹ → a⁻¹g → g(a⁻¹g)g⁻¹ = ga⁻¹ → ag⁻¹.
   - For conjugates, conjugate a by c⁻¹, absorb g, then conjugate by c.
2. This subgroup contains every other relator, so it contains their normal closure. If the other relators normally generate the whole group, the i-th relator can be replaced by any element.
3. By induction over a finite set of positions, all relators in those positions can be replaced by arbitrary elements, provided the remaining relators normally generate the group.
4. Let r present the trivial group on n generators. With n empty relators added, step 3 gives (r, 1^n) → (r, x) → (x, x) → (x, 1^n). So n empty relators always suffice.
5. Take r from the hypothesis. With zero empty relators, a reduction would be an Andrews-Curtis reduction of r itself, which is impossible.
6. Reduction fails at 0 and succeeds at n, so there is some k < n where it fails at k and succeeds at k+1. This is the Result.

## Why the hypothesis is needed

If the Andrews-Curtis conjecture held, every balanced r presenting the trivial group would reduce to x. The same moves, performed beside k idle empty relators, would reduce (r, 1^k) to (x, 1^k) for every k, so no such failure could occur. The theorem `reverse` below proves this: Result implies the hypothesis. An outright proof of Result would therefore disprove the Andrews-Curtis conjecture.

The hypothesis supplies only the failure at k = 0. The success at n, and hence the jump caused by a single empty relator, comes from the absorption argument in steps 1 to 4.

```lean
/-- One Andrews-Curtis move on a tuple of group elements indexed by any type `ι`:
invert an entry, multiply an entry by a different one, conjugate an entry, or swap two. -/
def Move {ι G : Type} [DecidableEq ι] [Group G] (p q : ι → G) : Prop :=
  (∃ i, q = Function.update p i (p i)⁻¹) ∨
  (∃ i j, i ≠ j ∧ q = Function.update p i (p i * p j)) ∨
  (∃ i, ∃ g : G, q = Function.update p i (g * p i * g⁻¹)) ∨
  (∃ i j, q = p ∘ Equiv.swap i j)

/-- `q` is obtained from `p` by finitely many moves. -/
abbrev Reach {ι G : Type} [DecidableEq ι] [Group G] (p q : ι → G) : Prop :=
  Relation.ReflTransGen Move p q

/-- The standard relators `x₁, …, xₙ`. -/
def std (n : ℕ) : Fin n → FreeGroup (Fin n) := fun i => FreeGroup.of i

/-- The relators `r` followed by `k` empty relators. -/
def pad {n : ℕ} (r : Fin n → FreeGroup (Fin n)) (k : ℕ) :
    Fin n ⊕ Fin k → FreeGroup (Fin n) :=
  Sum.elim r (fun _ => 1)

/-- Cancellation of empty relators fails for presentations of the trivial group: some
`(r, 1^k)` is not equivalent to `(x, 1^k)`, but one more empty relator on both sides
makes them equivalent. -/
def Result : Prop :=
  ∃ n k : ℕ, ∃ r : Fin n → FreeGroup (Fin n),
    k < n ∧ PresentsTrivial r ∧
      ¬ Reach (pad r k) (pad (std n) k) ∧
      Reach (pad r (k + 1)) (pad (std n) (k + 1))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**Verdict: not worth keeping as a new consequence.** It is the failure of Andrews-Curtis (AC) restated through a known stabilisation theorem.

**MATCH**
- The quantifiers, k < n, the non-reachability at k and the reachability at k+1 all agree with the Lean. `Move` and `Reach` apply to lists of any length, as the English says.
- "Same generators and same number of relators" is correct, since both sides have n + k relators.
- The remark about wedging on a 2-sphere is commentary, not part of `Result`. It is accurate.
- Two things the English should say more plainly:
  - k is not identified, and k = 0 is allowed. In that case the failure is just the original AC counterexample.
  - The "Result" section states the claim without a condition. It is conditional on AC failing, which only becomes clear later.

**FROM_WILD**
- In favour of YES: `Result` does need the hypothesis. The submission's own `reverse` theorem shows that Result implies Hypothesis, so it cannot follow from known mathematics alone.
- Against, and decisive: the two statements are equivalent, and the gap between them is filled by standard material.
  - Let P(k) mean "(r, 1^k) reduces to (x, 1^k)". The hypothesis is exactly "P(0) fails for some r".
  - P(n) always holds, with no hypothesis. This is the classical Tietze-type argument (steps 1–4).
  - "P(0) false, P(n) true, so there is a jump at some k < n" is only a discrete least-number step.
- The hypothesis is therefore used once, as the k = 0 endpoint. Its counterexample r is passed through unchanged, and nothing about its structure is used or learned.
- The single-relator jump looks striking, but any property that fails at 0 and holds at n has one. The proof does not say where it occurs, or whether one empty relator suffices for r itself. A real result would settle that, for example by showing P(1) always holds or by forcing k > 0.
- This falls under your "restatement" and "trivially instantiated" exclusions. The equivalence makes it a borderline call, and your rule sends doubt to NO.

**NOVELTY**
- I did not find the exact statement, "cancellation of one empty relator fails if AC fails", in print. NOT FOUND refers to that wording only. The substantive ingredient is known:
  - **"On the universal pairing for 2-complexes"**, https://arxiv.org/html/2312.07429. Remark 4.4(i) says that if two 2-complexes have isomorphic π₁ and l, m 2-cells, then L1 ∨ mS² and L2 ∨ lS² are 3-deformation equivalent. It follows from Tietze's theorem and is called essentially classical. For the trivial group with n relators on each side, this is the topological counterpart of "n empty relators suffice". The paper also treats the gap between stable equivalence and 3-deformation type as the central question, which is the same phenomenon.
  - **Encyclopedia of Mathematics**, https://encyclopediaofmath.org/wiki/Low-dimensional_topology,_problems_in. According to the search summary, any two presentations of a group become equivalent under AC moves plus insertion and deletion of redundant relations.
  - **P. Wright, "Group presentations and formal deformations"**, Trans. AMS 208 (1975). This is the standard link between presentation moves and 3-deformations. I saw it only as cited in search results.
- One caveat: 3-deformations also allow generators to be added and removed, while `Move` keeps them fixed. The fixed-generator version is therefore slightly sharper than the cited remark, but the absorption argument is the routine one.
- Searches covered:
  - AC with trivial, empty or redundant relators
  - wedging with S² and stable equivalence
  - whether one extra relator suffices
  - Hog-Angeloni–Metzler and Wright on 3-deformations
- Not checked: the full text of https://arxiv.org/pdf/2109.13844 and https://arxiv.org/pdf/1806.11493 (the PDFs did not extract), and the book *Two-Dimensional Homotopy and Combinatorial Group Theory*, the likeliest place for an explicit statement.
