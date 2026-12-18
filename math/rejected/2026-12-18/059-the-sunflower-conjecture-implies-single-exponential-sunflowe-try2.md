# The sunflower conjecture implies single-exponential sunflowers among words over an infinite alphabet

- Hypothesis: #59 Sunflower conjecture ([file](../../hypotheses/059-sunflower-conjecture.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [059-the-sunflower-conjecture-implies-single-exponential-sunflowe-try2.lean](059-the-sunflower-conjecture-implies-single-exponential-sunflowe-try2.lean)

## Result
For every r there is a constant C such that the following holds for every length k. Take any collection of more than C^k distinct words of length k whose letters are natural numbers (functions from {0,...,k-1} to ℕ). Some r of these words form a coordinate sunflower: at each position i, the r words either all have the same letter, or have pairwise different letters.

This is the vector form of the sunflower problem. The alphabet is unbounded, so no pigeonhole on letters is possible, and counting words gives no bound at all. The best unconditional arguments (the Erdős–Rado style peeling and the modern spread-set methods) give only superexponential bounds of the type (c r log k)^k.

## How it follows from the hypothesis
1. **Encoding a word as a set.** Send a word f of length k to its graph G(f) = { pair(i, f(i)) : i < k } ⊆ ℕ, where `pair` is Cantor's pairing function. Unpairing shows that pair(i, v) ∈ G(f) exactly when f(i) = v (`mem_graphSet`).
2. **Each graph has exactly k elements.** The map i ↦ pair(i, f(i)) is injective, because unpairing recovers i. So |G(f)| = k (`card_graphSet`).
3. **Different words have different graphs.** If G(f) = G(g), then for every i, pair(i, f(i)) ∈ G(g), so g(i) = f(i) (`graphSet_inj`). The family G(W) therefore has |W| > C^k members, all of size k.
4. **Apply the hypothesis.** The sunflower conjecture with parameter r gives a sunflower S ⊆ G(W) with r members and kernel Y. Pull it back to T = { f ∈ W : G(f) ∈ S }. G maps T onto S injectively, so |T| = r.
5. **Kernel letters are shared by everyone.** Fix a position i. Suppose two distinct words f, g in T agree at i. Then pair(i, f(i)) ∈ G(f) ∩ G(g) = Y. For any other h in T, G(h) ∩ G(f) = Y also contains this point, so h(i) = f(i). Every word in T therefore has the same letter at i.
6. **Otherwise the letters are all distinct.** If no two distinct words of T agree at i, their letters at i are pairwise different. So T is a coordinate sunflower.

## Why the hypothesis is needed
Without the hypothesis, the only known ways to find coordinate sunflowers among words give bounds that grow faster than any C^k: k!(r-1)^k from Erdős–Rado, and (c r log k)^k-type bounds from the spread-set method. The alphabet is infinite, so the number of words cannot be bounded by counting letters. The single-exponential rate comes entirely from the conjectured C(r)^k bound, carried through the graph encoding above.

The reverse direction is not a reindexing either. Sorting the elements of sets into words does not turn word sunflowers back into set sunflowers. For example, {1,2}, {2,3}, {3,4} are coordinatewise distinct but do not form a sunflower. Recovering set sunflowers from word sunflowers needs a separate random-colouring argument that loses a factor of about e^k.

```lean
/-- A finite family of words of length `k` over `ℕ` is a coordinate sunflower if at every
position the words either all carry the same letter or carry pairwise distinct letters. -/
def IsCoordSunflower {k : ℕ} (T : Finset (Fin k → ℕ)) : Prop :=
  ∀ i : Fin k, (∀ f ∈ T, ∀ g ∈ T, f i = g i) ∨ (∀ f ∈ T, ∀ g ∈ T, f ≠ g → f i ≠ g i)

/-- Single-exponential coordinate sunflowers among words over an infinite alphabet. -/
def Result : Prop :=
  ∀ r : ℕ, ∃ C : ℕ, ∀ k : ℕ, ∀ W : Finset (Fin k → ℕ), C ^ k < W.card →
    ∃ T : Finset (Fin k → ℕ), T ⊆ W ∧ T.card = r ∧ IsCoordSunflower T
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches the Lean Result: more than C^k distinct words of length k over ℕ contain r words that form a coordinate sunflower. The English adds commentary about unconditional bounds, but it claims nothing beyond the Result.
- **Why FROM_WILD is NO: the Result is just a special case of the hypothesis.** Lean already checked steps 1–6, so I only looked at what they show. The graph encoding turns words into k-uniform families that pick exactly one element from each block {pair(i, ·)}. These are partite (transversal) set systems. For such families, "the sets form a sunflower" and "the words form a coordinate sunflower" mean the same thing: the sets G(f) and G(g) share exactly the positions where f and g agree. So the Result is the Erdős–Rado conjecture restricted to k-partite families, and the proof just applies the hypothesis to the image family. That is a direct instantiation. The hypothesis isn't used to prove anything new; it is restated in a different encoding.
- **The submission concedes the converse.** Its own text says a random colouring recovers set sunflowers from word sunflowers at a cost of about e^k. That makes the Result equivalent to the full conjecture, with the constant changed. A statement equivalent to the hypothesis is a reformulation, not a consequence.
- **The multicolour/partite form is standard in the literature.** It is the form used in the Alweiss–Lovett–Wu–Zhang line of work and in Rao's survey. "Set System Blowups" states that the multicolour version has the same answer as the original "up to an exponential factor". So this is a known reformulation, not a new result.
- **Searches:** "sunflower conjecture k-partite families equivalent random colouring e^k transversal".
- **Sources:**
  - [Rao, "Sunflowers: from soil to oil" (ECCC 2022/005)](https://eccc.weizmann.ac.il/report/2022/005/download)
  - [Set System Blowups (arXiv 2003.11202)](https://arxiv.org/html/2003.11202v4)
  - [AMS Bulletin sunflower survey](https://www.ams.org/bull/2023-60-01/S0273-0979-2022-01777-6/S0273-0979-2022-01777-6.pdf)
  - [ALWZ-related (par.nsf.gov)](https://par.nsf.gov/servlets/purl/10221621)
- **Verdict:** not worth keeping. It is a restatement of the conjecture.
