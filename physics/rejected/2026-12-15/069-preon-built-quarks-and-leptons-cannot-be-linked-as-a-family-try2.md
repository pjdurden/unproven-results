# Preon-built quarks and leptons cannot be linked as a family tree, even after any one of them is removed

- Hypothesis: #69 Quarks and electrons are composite ([file](../../hypotheses/069-quarks-and-electrons-are-composite.md), [Lean](../../formal/H069.lean))
- Date: 2026-12-15
- Status: REJECTED
- Lean: [069-preon-built-quarks-and-leptons-cannot-be-linked-as-a-family-try2.lean](069-preon-built-quarks-and-leptons-cannot-be-linked-as-a-family-try2.lean)

## Result

Remove any one of the twelve quarks and leptons from the table, whichever you like. Among the remaining eleven, at least one of these holds:

1. **Identical pair.** Some fermion contains the same basic species at least twice.
2. **Closed ring.** There are n ≥ 2 different fermions f₀, ..., fₙ₋₁ and n different basic species p₀, ..., pₙ₋₁. Species pᵢ sits inside both fᵢ and the next fermion fᵢ₊₁, and the last species pₙ₋₁ sits inside both fₙ₋₁ and f₀.

Join each fermion to the species inside it. If no fermion repeats a constituent, this network of shared parts always contains a loop, so it is never a branching tree. No single fermion is responsible for this, because the statement survives deleting any one of them.

The first alternative also matters physically. Two identical spin-1/2 constituents in one bound state must be distinguished by some further label or by their motion, the issue that color resolved for quarks. This remark is interpretation. The theorem itself concerns only constituent content, and it makes no claim about reaction rates or dynamics.

## How it follows from the hypothesis

1. Fix the removed fermion x. If another fermion contains some species twice, the first alternative holds. Otherwise all eleven remaining fermions have pairwise distinct constituents.
2. The eleven remaining fermions use at most eleven species, because the hypothesis allows fewer than twelve. So the remaining set S is nonempty and uses no more species than it has members.
3. Prune S. If a species p occurs in only one member f of S, delete f. This removes at least one species and exactly one fermion, so the inequality "species ≤ fermions" survives.
4. Pruning never empties the set. If f were the last member, S would use at most one species, but f has at least two distinct constituents. This is the first use of compositeness.
5. Pruning therefore stops at a nonempty core in which every constituent of every member also occurs in a different member.
6. Walk through the core. From a fermion f and a constituent p, move to a different fermion g containing p, then pick a constituent q ≠ p of g. Such a q exists because g has at least two distinct constituents. This is the second use of compositeness. The walk never ends and never turns straight back.
7. There are finitely many fermions, so the walk repeats itself. Take the smallest distance d > 0 at which a fermion or a species recurs. Since consecutive entries differ, d ≥ 2.
8. Within a window of length d, all fermions are different and all species are different. If a fermion recurs, the window starting there closes up. If a species recurs, the window starting one step later closes up. Either way this is a ring, and it avoids x.

## Why the hypothesis is needed

Each half of the preon claim is needed separately, and both failures are proved in Lean.

- **Without compositeness.** Take four pointlike basic fields (up, down, charged lepton, neutrino types), each shared by all three generations. Only four species are used, yet the result fails. A fermion with one constituent cannot hold a pair, and it cannot link two different species in a ring. This is `needs_composite`, and it gives `needs`. The same argument (`pointlike_no_result`) covers every world in which all quarks and leptons are elementary.
- **Without "fewer".** Give each fermion two private constituents, 24 species in all. Every fermion is composite, yet nothing is shared and nothing is repeated, so the result fails. This is `needs_fewer`.

```lean
/-- A closed ring of `n ≥ 2` different fermions `f 0, ..., f (n-1)` and `n` different basic
species `p 0, ..., p (n-1)`: species `p i` is a constituent of `f i` and also of the next
fermion around the ring (the index after `n-1` is `0`). -/
def IsRing (w : World) (n : ℕ) (f : ℕ → Fermion) (p : ℕ → Fin w.nBasic) : Prop :=
  2 ≤ n ∧
  (∀ i j, i < n → j < n → f i = f j → i = j) ∧
  (∀ i j, i < n → j < n → p i = p j → i = j) ∧
  (∀ i, i < n → p i ∈ w.content (f i) ∧ p i ∈ w.content (f ((i + 1) % n)))

/-- Whichever fermion `x` is removed, among the others either some fermion contains two
identical constituents, or there is a closed ring of different fermions in which neighbours
share constituents of pairwise different species. -/
def Result (w : World) : Prop :=
  ∀ x : Fermion,
    (∃ f : Fermion, f ≠ x ∧ ∃ p : Fin w.nBasic, 2 ≤ Multiset.count p (w.content f)) ∨
    (∃ (n : ℕ) (f : ℕ → Fermion) (p : ℕ → Fin w.nBasic),
      IsRing w n f p ∧ ∀ i, i < n → f i ≠ x)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: NOT FOUND

NOTES:

**MATCH**
- The numbered body (identical pair or closed ring, for every removed x) matches `Result`. The headline does not.
- The headline says preon-built quarks and leptons "cannot be linked as a family tree", with no exception. `Result` is a disjunction, and the tree claim fails whenever the repeated-constituent branch is the one that holds.
- Counterexample to the headline, using the write-up's own network ("join each fermion to the species inside it"):
  - Take five species: a, b, c, d, n, with charges 1/3, −1/6, −1/2, 0, 0.
  - In every generation set u = {a,a}, down = {b,b}, charged lepton = {c,c}, neutrino = {d,d}.
  - In one generation only, add {n,n} to each of the four fermions.
  - Charges add up correctly, every fermion has at least 2 constituents, and 5 < 12, so `Hypothesis` holds (with radius 1).
  - The network has 12 + 5 = 17 nodes and 12 + 4 = 16 links, and it is connected. It is therefore a tree.
  - `Result` still holds here, but only through the identical-pair branch.
- The body does add the needed condition ("If no fermion repeats a constituent"). The headline drops it, so the English claims more than the Lean.
- The remark on spin-1/2 statistics is also outside the theorem, but it is labelled as interpretation, so I do not count it against the match.

**FROM_WILD**
- In its favour: both halves of the hypothesis are used, and the two failure examples show that neither can simply be dropped. The result does not follow from the modelling assumptions alone.
- It still fails your test, because it is a special case of elementary graph counting:
  - If no constituent repeats, the 11 remaining fermions give at least 22 links.
  - There are at most 11 + 11 = 22 nodes, and a graph without loops on 22 nodes has at most 21 links. So a loop exists.
- In general terms, any n ≥ 1 sets of size at least 2 on at most n points contain a Berge cycle. Preons enter only by supplying "size at least 2" and "fewer than 12".
- Replace fermions and preons with committees and members, and the theorem and proof are unchanged. Charge, mass, radius, generations and binding play no part.
- "Survives removal of any one fermion" is not a separate physical finding. It is the one unit of slack in 11 < 12.
- It says little about actual preon models. In the file's own rishon example (TTV, T̄V̄V̄, T̄T̄T̄, V̄V̄V̄) every fermion repeats a constituent, so the first branch holds at once and the ring statement adds nothing.
- This is a judgement call on "special case" versus "really used". Your rule for unsure cases also gives NO.

**NOVELTY**
- I ran three web searches: preon models with shared constituents, graph cycles or combinatorial theorems; Berge-acyclic hypergraph edge counting; and preon counting with rishon and repeated-constituent statistics. I read search results only, not full papers.
- No source stated this ring-or-repeat result for preons.
- NOT FOUND applies to the preon wording only. The underlying mathematics is a routine consequence of the bound on links in a forest. I did not find a page stating that exact corollary, but the definitions it needs are standard.
- Nearest preon work:
  - "Preon Trinity" makes a different counting claim, that six leptons and six quarks need at least five different preons in the haplon sense: https://arxiv.org/pdf/hep-ph/9802339
  - "Higgs Pain? Take a Preon!" is a related preon-model paper: https://arxiv.org/pdf/hep-ph/9709227
  - "A topological model of composite preons" uses braids, not shared-constituent networks: https://arxiv.org/abs/hep-ph/0503213
  - General background: https://en.wikipedia.org/wiki/Preon
- Nearest mathematics:
  - "Hypergraph Acyclicity Revisited" covers acyclicity notions for hypergraphs, including Berge acyclicity: https://arxiv.org/pdf/1403.7076
  - "Avoiding long Berge cycles" covers extremal results on Berge cycles: https://arxiv.org/pdf/1805.04195

**Verdict:** not worth keeping. It is a correct but elementary counting lemma with preon labels, and its headline is false as worded. Fixing the headline would repair MATCH but not FROM_WILD.
