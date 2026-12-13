# Every Ord-length sequence of sets of ordinals agrees below some limit ordinal with a later term

- Hypothesis: #73 Vopenka's principle ([file](../../hypotheses/073-vopenka-s-principle.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [073-every-ord-length-sequence-of-sets-of-ordinals-agrees-below-s-try1.lean](073-every-ord-length-sequence-of-sets-of-ordinals-agrees-below-s-try1.lean)

## Result
Let F be any class function that assigns a set of ordinals F(x) to each ordinal x, with everything in universe 0. Then there are ordinals x < x' such that x is a nonzero limit ordinal and F(x) and F(x') contain exactly the same ordinals below x.

Equivalently: take any sequence of binary sequences that runs through all the ordinals, with one node per level. It cannot be an antichain at limit levels, because some node at a limit level is always extended by a later node. This is a coherence principle like subtlety, but stated for the whole class of ordinals.

## How it follows from the hypothesis
1. Fix F. For each ordinal γ, define a binary relation `vRel F γ` on the ordinals ≤ γ as follows.
   - Loops occur only at 0 and at the top element γ.
   - Below the diagonal, x relates to succ z exactly when z ∈ F(x). This part codes F.
   - Above the diagonal, 0 relates to every y > 1, and each x ≠ 0 relates to succ x. This part pins down 0 and the successor map.

   Transfer this relation to a universe-0 copy (`Shrink`) of `Iic γ`, taking γ = α + 2. Call the resulting structure `mkStr F α`.
2. Any elementary embedding φ : mkStr F α → mkStr F β induces an injective map j : Iic γ_A → Iic γ_B. This map preserves `vRel` in both directions (`relMap_iff`, `transfer`, `fromEmb`).
3. Loops are preserved, so j maps {0, top} into {0, top}. In A there is an edge 0 → top, but in B there is never an edge top → 0. So j fixes 0 and sends the top of A to the top of B.
4. If α ≠ β, the top moves, so there is a least moved point κ (the critical point). Since j(0) = 0, κ ≠ 0. Injectivity then gives j(κ) > κ.
5. κ is a limit ordinal:
   - κ = 1 is ruled out by the edges 0 → y for y > 1.
   - κ = succ y with y ≠ 0 is ruled out by the successor edge y → succ y.
6. For every y < κ we have succ y < κ, so j fixes succ y. The row part of the relation then gives y ∈ F(κ) ↔ y ∈ F(j κ). So x = κ and x' = j κ witness the Result.
7. Suppose the Result fails for F. By steps 2 to 6, any elementary embedding between two members of the family forces α = β. In particular `mkStr F` is injective, so its range is as large as Ordinal.{0} and is not small. The Hypothesis then supplies two distinct members of the range with an elementary embedding between them, which is a contradiction.

## Why the hypothesis is needed
The Result says that the class of all ordinals reflects coherence for an arbitrary class-length sequence. Nothing like this holds for sequences of set length. For example, on ω₁ one can code each ordinal into its own set so that no two terms agree in the required way. The principle has the strength of subtlety, which lies above inaccessibility. The ZFC-plus-universes reasoning available in Lean only shows that the universe is inaccessible, so it should not be able to produce coherent pairs for an arbitrary F. The proof obtains these pairs from the critical point of an embedding that Vopenka's principle supplies.

```lean
def Result : Prop :=
  ∀ F : Ordinal.{0} → Set Ordinal.{0},
    ∃ x x' : Ordinal.{0}, x ≠ 0 ∧ (∀ y < x, Order.succ y < x) ∧ x < x' ∧
      ∀ y < x, (y ∈ F x ↔ y ∈ F x')
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:

**1. Match.** In the Lean statement, `x ≠ 0 ∧ ∀ y < x, succ y < x` is exactly "x is a nonzero limit ordinal". The condition `∀ y < x, (y ∈ F x ↔ y ∈ F x')` with x < x' is exactly "F(x) and F(x') contain the same ordinals below x". "Universe 0" correctly records that F is a class-length function on Ordinal.{0}. The English restatement with binary sequences ("some limit-level node is extended by a later node") says the same thing. One caveat: the hypothesis card's "If true" line talks about embedding Ord into graphs, which is a different consequence from this Result. That does not affect the match.

**2. Does it rest on the wild part?** Yes. The Result says the height κ of Type 0 has the pair half of subtlety ("pair property" below), for every κ-sequence of subsets of κ. It says nothing about clubs.
- Lean's base strength is roughly ZFC plus ω inaccessibles. That cannot show the universe height has this property: inaccessibility gives no subtle-type coherence.
- The property fails at small heights. For example, on ω₁ you can give each α a different real r_α ⊆ ω and set A_α = r_α. Then no pair agrees.
- So the proof genuinely needs a strong hypothesis. The argument uses Vopěnka's principle in an essential way: it takes the critical point of an elementary embedding between coded structures, which is the standard Vopěnka-to-subtlety technique. This is neither decorative nor a direct instance of the hypothesis.
- The modelling choices are faithful: classes are `Set BinStr` in Type 1, and "not set-sized" is `¬Small.{0}`. I see no degenerate shortcut.

**3. Novelty.** This is a weak form of "Ord is subtle", a class principle studied in the literature. Subtle cardinals are known to be equivalent to a weak form of Vopěnka cardinals, which is Friedman's characterization: for every κ-sequence of structures, some earlier one embeds into a later one. Deriving subtle-type pair properties from Vopěnka-style embedding principles by taking the critical point is standard. The Result is essentially the known "VP ⇒ Ord has subtle-type reflection" argument, specialised to the existence of one pair and with no club requirement. It is a correct formalization of a known implication, not a new result.

My web search did not turn up a source that states "VP ⇒ Ord is subtle" word for word. The KNOWN verdict rests on the subtle/weak-Vopěnka equivalence above and on how standard the critical-point argument is.

Sources:
- [Subtle cardinal (Wikipedia)](https://en.wikipedia.org/wiki/Subtle_cardinal)
- [Weak compactness cardinals for strong logics and subtlety properties of the class of ordinals (arXiv 2411.17568)](https://arxiv.org/pdf/2411.17568)
- [Patterns of Structural Reflection in the large-cardinal hierarchy (arXiv 2210.07120)](https://arxiv.org/pdf/2210.07120)
- [The large cardinal strength of Weak Vopěnka's Principle (arXiv 1907.00284)](https://arxiv.org/pdf/1907.00284)
- [The Vopěnka principle is inequivalent to but conservative over the Vopěnka scheme (arXiv 1606.03778)](https://arxiv.org/pdf/1606.03778)
- [[FOM] Graphs vs. Ord](https://cs.nyu.edu/pipermail/fom/2013-March/017175.html)
