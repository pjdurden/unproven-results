# In a union-closed family, a fixed list of questions finds an element of a random member in fewer than two questions on average

- Hypothesis: #58 Union-closed sets conjecture ([file](../../hypotheses/058-union-closed-sets-conjecture.md), [Lean](../../formal/H058.lean))
- Date: 2026-11-25
- Status: PROVED IN LEAN from the hypothesis (no extra axioms); proof attempts without the hypothesis failed (evidence, not proof); not reviewed by a human; rebuilt and re-read at 9pm
- Lean: [058-in-a-union-closed-family-a-fixed-list-of-questions-finds-an.lean](058-in-a-union-closed-family-a-fixed-list-of-questions-finds-an.lean)
- Paper (preprint): [058-in-a-union-closed-family-a-fixed-list-of-questions-finds-an.pdf](058-in-a-union-closed-family-a-fixed-list-of-questions-finds-an.pdf) ([LaTeX source](058-in-a-union-closed-family-a-fixed-list-of-questions-finds-an.tex)), DOI [10.5281/zenodo.25428374](https://doi.org/10.5281/zenodo.25428374)

## Result
Let F be a nonempty finite union-closed family of nonempty finite sets. A secret member S of F is chosen uniformly at random. You ask "is a1 in S?", "is a2 in S?", and so on, following one list fixed in advance, and stop at the first yes.

Some list always reaches a yes, whatever S is, and its average number of questions is strictly less than 2. This bound does not depend on the size of F, the size of the ground set, or the sizes of the members.

The constant 2 cannot be lowered. For all nonempty subsets of an r-element set, asking the r elements in order gives a total of 2^(r+1) - 2 - r questions over 2^r - 1 sets. No order does better, and the average tends to 2. This sharpness remark is not part of the Lean statement.

## How it follows from the hypothesis
1. Turn F into a family of `Set`s by coercion. The hypothesis gives an element a lying in at least half of the members of F (`frankl`).
2. Ask about a first. The members for which the answer is no form F0 = {S in F : a not in S}. This is again union-closed, omits the empty set, and has at most |F|/2 members.
3. For any continuation l, the total question count satisfies total(F, a :: l) = |F| + total(F0, l) (`total_cons`). Every member costs one question, and only members of F0 cost more.
4. If F0 is empty, the list [a] works, with total |F| < 2|F|.
5. Otherwise, strong induction on |F| gives a list l for F0 with total less than 2|F0|, which is at most |F|. So a :: l has total less than |F| + |F| = 2|F|.
6. Every member is hit, either by a or, if it lies in F0, by l.

## Why the hypothesis is needed
The argument uses the popular element repeatedly, on a shrinking sequence of union-closed families, and needs the exact proportion 1/2 each time. If only a proportion c were guaranteed, the same argument would give the average 1/c. The entropy-type constant of about 0.382 therefore gives only about 2.618.

Elementary transversal arguments bound the length of a hitting list by about log2 |F|, but they do not bound the average by a constant.

The result is also not a visible rephrasing of the conjecture. It bounds an average over a whole list and does not say that any single element lies in half of the sets. I do not know a proof of it without the hypothesis, or a derivation of the hypothesis from it. I had no Lean compiler available here, so the code below has not been compiled.

```lean
/-- The number of questions asked when we go through the list in order, asking of each
element whether it belongs to `S`, and stop at the first positive answer
(or at the end of the list). -/
def questions {α : Type} [DecidableEq α] : List α → Finset α → ℕ
  | [], _ => 0
  | a :: l, S => if a ∈ S then 1 else 1 + questions l S

/-- For every nonempty finite union-closed family of nonempty finite sets there is a fixed
list of elements which meets every member, and for which the average number of questions
needed to find an element of a uniformly random member is less than two. -/
def Result : Prop :=
  ∀ (α : Type) [DecidableEq α] (F : Finset (Finset α)),
    F.Nonempty → ∅ ∉ F → (∀ S ∈ F, ∀ T ∈ F, S ∪ T ∈ F) →
      ∃ l : List α, (∀ S ∈ F, ∃ a ∈ l, a ∈ S) ∧
        ∑ S ∈ F, questions l S < 2 * F.card
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: NOT FOUND
NOTES:

**Match.**
- `questions l S` is the number of questions up to the first yes, or the list length if there is none.
- Result says one fixed list, depending on F but not on S, meets every member and has total < 2|F|. That is exactly "average strictly less than 2".
- The hypotheses (F nonempty, ∅ ∉ F, union-closed, finite sets) are all in the English. F is drawn uniformly, as `∑ S ∈ F` encodes.
- The sharpness remark is explicitly marked as outside Lean. It is correct: the total is Σ_{k<r}(2^{r-k}−1) = 2^{r+1}−2−r, and by symmetry no order does better.
- The Lean Hypothesis is a faithful form of Frankl. It also allows infinite members and ground sets, which is harmless because the family is finite.

**From wild.** I looked for an unconditional proof and did not find one.
- Iterating the best known frequency constant (about 0.382) gives only about 2.62. Short hitting lists (about log2|F|) bound the length, not the average.
- Element-frequency averaging and Reimer's average-size bound do not control first-hit times. For example, a random order has expected cost (n+1)/(|S|+1) for a member of size |S|.
- The bound of 2 appears out of reach of the standard entropy method. The approximately union-closed examples that block that method at (3−√5)/2, where members are essentially random of density 0.38, also have average about 2.62.
- The modelling does not make Result trivial. The list cannot adapt, there are no junk values, and ∅ is excluded.
- Frankl is used at every stage on shrinking subfamilies, and the exact 1/2 is needed, so the use is not decorative or a single instance.
- Result is not an evident restatement. A list may compensate for a first element below 1/2 with later ones, so Result does not obviously give Frankl back.

**Reservations.** The derivation is short, just a greedy recursion with a geometric sum, so its depth is modest. I have not proved that Result is open; I only failed to find a proof. The claim's statement that it knows no proof without the hypothesis is consistent with this.

**Novelty.** I ran three searches, reading the result lists and summaries but not the papers in full:
1. Union-closed with greedy hitting set, min-sum set cover and average queries below 2.
2. Averaged Frankl with element orderings, first-hit index, transversals and decision lists.
3. Iterated Frankl with k elements hitting a 1−2^−k fraction and log-size transversals (extended search).

None of them returned this statement. The nearest items are different in kind:
- Survey: [The journey of the union-closed sets conjecture](https://arxiv.org/pdf/1309.3297)
- Average set size: [An averaging result for union-closed families of sets](https://arxiv.org/html/2509.12537v1)
- Several frequent elements: [Frequent elements in union-closed set families](https://arxiv.org/html/2412.03862v3) and [Cui–Hu, S-Frankl version](https://arxiv.org/abs/1711.04276v2)
- Averaging method: [On the scope of averaging for Frankl's conjecture](https://www.math.u-szeged.hu/~mmaroti/pdf/2009%20On%20the%20scope%20of%20averaging%20for%20Frankls%20conjecture.pdf)
- Entropy bounds: [Improved lower bound for Frankl's conjecture](https://arxiv.org/pdf/2211.11731), [non-uniform distributions](https://arxiv.org/pdf/2305.19338) and [Kalai's blog on Gilmer](https://gilkalai.wordpress.com/2022/11/17/amazing-justin-gilmer-gave-a-constant-lower-bound-for-the-union-closed-sets-conjecture/)
- Background: [Wikipedia, Union-closed sets conjecture](https://en.wikipedia.org/wiki/Union-closed_sets_conjecture)

## 9pm verification (clean Lean rebuild + separate agent)
Clean rebuild, axiom gate and kernel replay passed.

Blind reading:
**Overall status.** The code contains four definitions and no theorem. `Hypothesis` and `Result` are propositions that are only named, and neither is asserted or proved. The code also doesn't state `Hypothesis → Result`. Both quantify only over types in `Type` (universe 0).

## `UnionClosed F`
Let α be a type in `Type` and F any set of subsets of α, with no finiteness required of α, F or the members. The definition says: for all S ∈ F and T ∈ F, S ∪ T ∈ F.

- Only binary unions are required. By induction this gives unions of finitely many, but at least one, members. Infinite unions are not required in general.
- The empty union is not required, so ∅ need not be in F.
- S = T is allowed and trivial.
- The empty family, every singleton family {S}, and {∅} are all union-closed.

## `Hypothesis`
For every type α and every family F of subsets of α, suppose that:

1. F has finitely many members
2. F has at least one member
3. F is not exactly {∅}
4. F is union-closed

Then there is an element a of α such that |F| ≤ 2 · |{S ∈ F : a ∈ S}|.

- **Finiteness:** only the number of members is finite. The members and α may be infinite. This is formally more general than the version with finite sets, but equivalent to it: elements lying in exactly the same members can be identified, leaving finitely many classes.
- **`ncard` junk:** `Set.ncard` is 0 on infinite sets. This never triggers, because F is finite and the counted set is a subset of F.
- **"At least half":** this is stated by multiplication, so there is no division or rounding. The inequality is non-strict; for odd |F| it means a count of at least (|F|+1)/2.
- **∅ as a member:** ∅ may be in F, and if so it counts in |F| but never in the count for a. Example: F = {∅, S} with S ≠ ∅ gives 2 ≤ 2·1, which holds with equality.
- **Where a lives:** a is only required to be in α. But |F| ≥ 1 forces the count to be at least 1, so a is automatically in some member.
- **Empty α:** the only subset is ∅, so a nonempty F must be {∅}, which is excluded. The case is vacuous.
- **Necessity of exclusions:** F = {∅} would fail (1 ≤ 0 is false). F = ∅ would give 0 ≤ 0, true if α is nonempty and false if α is empty.
- **Singleton F = {S}, S ≠ ∅:** true, with any a ∈ S.

This is a faithful statement of Frankl's conjecture.

## `questions l S`
Here l is a finite list, S is a finite set, and the value is a natural number.

- If some entry of l is in S, the value is the **1-based position of the first such entry**.
- If no entry of l is in S, the value is **the length of l**. There is no failure penalty or failure flag.
- `questions [] S = 0` for every S, and `questions l ∅ = l.length`.
- **A success at the last position and a total failure give the same value**, for nonempty l.
- Nothing is deduced from earlier answers. Repeated entries are charged again, as are entries that cannot be in S and questions whose answer is already forced.
- The decidable equality is used to decide `a ∈ S`. The value does not depend on which instance is used.

## `Result`
For every type α, every decidable-equality instance on it, and every finite set F of finite subsets of α, suppose that F is nonempty, ∅ ∉ F, and F is closed under binary union.

Then there is a finite list l of elements of α such that **both** hold:

1. every S ∈ F contains at least one entry of l
2. (∑ over S ∈ F of `questions l S`) < 2·|F|

- **Parsing:** the sum ends before `<`, so this is (∑ …) < 2·|F|, not a sum of propositions. Both conjuncts concern the same l.
- **Order of quantifiers:** l may depend on α, the instance and F, but not on S. The strategy is fixed and non-adaptive, apart from stopping at the first success.
- **Average:** F is nonempty, so (2) is exactly "the uniform average over distinct members is strictly less than 2". There is no division, subtraction or probability in the statement.
- **Role of (1):** since every member is hit, the run-off-the-end case never affects the sum, and each term is at least 1. Without (1), l = [] would give sum 0 and make the statement trivial.
- **Shape of l:** l may contain duplicates and elements outside every member. These are permitted, but never help. l is automatically nonempty, because F is nonempty and must be hit.
- **Finiteness:** F and all its members are finite, but α may be infinite.
- **Empty α:** vacuous, since the only finite subset is ∅, which is excluded.
- **Singleton F = {S}:** S ≠ ∅, so l = [a] with a ∈ S gives 1 < 2.
- **Common element:** if some a is in every member, l = [a] gives |F| < 2|F|.
- **Strictness:** an average of exactly 2 does not suffice.
- **Excluded cases:** if F were empty, the inequality would be 0 < 0, which is false. If ∅ ∈ F, condition (1) would be unsatisfiable.

## Docstrings versus code
I find no substantive mismatch. Two wording points:

- The `Hypothesis` docstring's "finite … family" means finitely many members, not finite members.
- "Number of questions needed" in `Result` means the cost of this particular sequential list procedure, including a final question whose answer is already forced. It does not mean the cost of an optimal adaptive strategy.

Referee:
MATCH: YES
FROM_WILD: YES
NOVELTY: NOT FOUND
NOTES:

**Match.** Result says exactly the main claim: for a finite nonempty union-closed F with ∅ ∉ F, one fixed list hits every member and has uniform average cost strictly below 2.
- The hitting clause excludes the trivial list `[]`.
- The list depends only on F, not on S.
- The sharpness remark is outside Result, but the English says so explicitly. It is correct: for all nonempty subsets of an r-set, each question can catch at most half of the remaining subsets plus the all-ones correction.
- The fallback averages (1/c, about 2.618) and the "I do not know" comments are commentary, not claims of Result.

**From wild.** I tried to remove the hypothesis and could not.
- *Known constants:* the best general frequency constant, about 0.382, gives only about 2.618 by the same greedy argument. Transversal bounds of about log2|F| control the list length, not the average.
- *Small transversals:* take an inclusion-minimal hitting set A. Every nonempty trace on A occurs, because the private members can be unioned together. For |A| ≤ 3 a good ordering gives average below 2 unconditionally.
- *Where that breaks:* at |A| = 4 this trace argument fails. If the four singleton traces carry almost all the weight, querying A alone averages about 2.5. Union-closure then has to produce a popular element outside A, which is a Frankl-type difficulty. So Result is unconditional when the transversal number is at most 3, but I found no general unconditional proof.
- *Restatement check:* taking disjoint products of F ∪ {∅} turns Result into this statement: some list l satisfies Σ questions ≤ 2 · (number of members hit). Length-1 lists give exactly Frankl. Length-2 lists already give the weaker |G_a| + 2|G_ab| ≤ |G|, where G_a and G_ab are the members avoiding a, and avoiding both a and b. Result therefore looks like a genuine relaxation, not a visible restatement or special case. I have not proved non-equivalence.
- *Use of the hypothesis:* it is applied recursively to the subfamilies of members avoiding the elements already asked, and it needs the full constant 1/2 each time.

**Hostile caveats.** The proof is short: a standard greedy min-sum-set-cover argument giving a geometric-series bound. The value is in the formulation, not the depth. I also did not rule out that some unconditional argument exists. My failure to find one is not proof.

**Novelty.** Four searches combined "union-closed/Frankl" with min-sum set cover, average or expected number of questions, greedy or transversal hitting sets, element orderings, decision lists and sequential testing. None returned this statement. Near misses:
- [Survey: The journey of the union-closed sets conjecture](https://arxiv.org/pdf/1309.3297): search summary only; it surfaced equivalent formulations and averaging, but no query-order result.
- [Conjectures on union-closed families of sets](https://arxiv.org/abs/2310.02482): abstract read; it compares members containing a set B with members disjoint from B, with no ordering or cost bound. Two strengthenings inside the paper were not read.
- [New Conjectures for Union-Closed Families](https://arxiv.org/pdf/1512.00083): search summary only; optimization reformulations.
- [A stronger version of Frankl's conjecture](https://arxiv.org/pdf/1711.04276): the PDF was unreadable, so I could not check it.
- [Further analysis on the second frequency](https://arxiv.org/html/2412.03863): search summary only; about the second-most-frequent element.
- [Chain conditions and optimal elements](https://arxiv.org/abs/2412.18740v3): search summary only; it uses "optimal elements" but no ordering.
- [Wikipedia: Union-closed sets conjecture](https://en.wikipedia.org/wiki/Union-closed_sets_conjecture): search summary only; nothing relevant surfaced.
