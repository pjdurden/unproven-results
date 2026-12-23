# In a one-electron universe, electrons can outnumber positrons by at most one

- Hypothesis: #30 One-electron universe ([file](../../hypotheses/030-one-electron-universe.md), [Lean](../../formal/H030.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [030-in-a-one-electron-universe-electrons-can-outnumber-positrons-try1.lean](030-in-a-one-electron-universe-electrons-can-outnumber-positrons-try1.lean)

## Result
Take any finite collection of electrons in the universe. Then the universe contains a set of positrons that is at most one smaller. So electrons outnumber positrons by at most one, and a one-electron universe can never be dominated by matter. This holds for open and closed world lines and for finite and infinite histories.

## How it follows from the hypothesis
1. Pick the indexing of the single world line that the hypothesis gives. It is either an interval `I` of integers or a cycle `ZMod n`. Use it to define a position function `idx` that sends each particle to its place on the line, and a segment function `seg` that sends a place back to its particle. These two functions undo each other (`idxO_eq`, `segO_eq`, `segO_idxO`, `idxO_segO`, and the cyclic versions).
2. Two consecutive segments are `Joined`, so the charge of the next segment is minus the charge of the current one. The next segment after an electron is therefore a positron (`joinedO`, and `h` in the cyclic case).
3. Map each electron `p` in `A` that has a successor on the line to the segment `seg (idx p + 1)`. By step 2 every image is a positron. The map is injective because `seg` and `idx` are inverse bijections and `+1` is injective.
4. Closed line: every place has a successor, so all of `A` maps injectively to positrons, and `|B| = |A|`.
5. Open line: suppose two electrons in `A` had no successor in `I`. If their places differed, the smaller place plus one would lie between them. Since `I` is order-connected, that place would be in `I`, which is a contradiction. So at most one electron in `A` lacks a successor (`card_le_one` on `A \ A'`). Then `|A| ≤ |A \ A'| + |A'| ≤ 1 + |B|`.

## Why the hypothesis is needed
Ordinary physics has no such constraint. Two eternal electrons at rest with no positrons (`twoElectrons`) satisfy every axis of `World`. In that world, for `A = {0, 1}` the only possible set of positrons is empty, and `2 ≤ 0 + 1` fails. The bound comes entirely from the zigzag structure. Each reversal of the single line turns an electron into a positron, and a line that is a single connected chain has room for at most one unmatched end.

```lean
def Result (w : World) : Prop :=
  ∀ A : Finset ℕ, (∀ p ∈ A, p ∈ w.particles ∧ w.charge p < 0) →
    ∃ B : Finset ℕ, (∀ q ∈ B, q ∈ w.particles ∧ 0 < w.charge q) ∧ A.card ≤ B.card + 1
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:

**Why MATCH is NO**
- The first sentences of the English claim do match Result. For any finite set A of electrons there is a set B of positrons with |A| ≤ |B| + 1. These are counted over the whole history of the universe.
- The claim then goes further than Result in two places:
  1. **"A one-electron universe can never be dominated by matter."** The physical objection is about a single time slice: how many electrons and positrons exist now. Result says nothing about any slice. It counts world-line segments across all of time. Result alone does not rule out a world where today's slice is all electrons and the positrons sit at other times. The slice statement is the one that matters for "visible matter is electron dominated," and it would need a separate argument about how many times the line crosses each slice. That argument was not proved.
  2. **"This holds for … infinite histories."** Result does hold there, but it says almost nothing. If there are infinitely many positrons, any finite A is covered whatever the ratio or local density. So "never dominated" is not supported in the infinite case either.
- Small point: Result bounds electrons over positrons only. It says nothing about positrons outnumbering electrons, though the English doesn't claim that either.

**Why FROM_WILD is YES (but weak)**
- Result is false without the hypothesis. The `twoElectrons` world satisfies every axiom of `World` and breaks the bound.
- The bound comes from the zigzag structure itself. Consecutive segments have opposite charge, and a single chain indexed by an order-connected set or a cycle leaves at most one electron without a successor. That is the wild content, not a modelling side-assumption.
- But it is a thin consequence: an alternating chain has counts that differ by at most one. The charge flip is written straight into `Joined`, so most of the work is the definition. It is close to a restatement.

**Why NOVELTY is KNOWN**
- This is the standard objection to Wheeler's idea. Feynman recalled it in his 1965 Nobel lecture: there aren't as many positrons as electrons. Wheeler replied that the missing positrons might be hidden in protons.
- The hypothesis's own "Status" line already states it: equal numbers are needed on each time slice. The formal result is a weaker, all-of-history version of that known point.

**Verdict:** not worth keeping. It is the textbook objection, formalized in a weaker form than the physical claim, and the English oversells it.

Search: "one-electron universe objection equal numbers electrons positrons Feynman Nobel lecture." I did not find the passage quoted directly in the Cambridge PDF that came up.

Sources:
- [Wikipedia: One-electron universe](https://en.wikipedia.org/wiki/One-electron_universe)
- [PBS Space Time: The One-Electron Universe](https://www.pbs.org/video/the-one-electron-universe-i1nqof)
- [IFLScience](https://www.iflscience.com/the-strange-theory-that-there-is-only-one-electron-in-the-universe-73818)
- [Science Focus](https://www.sciencefocus.com/space/electrons-universe-number-theory)
- [Cambridge PDF: "The Reason for Antiparticles"](https://cambridge.org/core/services/aop-cambridge-core/content/view/9D72E7C9045A9C0797DD952678F03C75/9781107590076c1_p1-60_CBO.pdf/the-reason-for-antiparticles.pdf)
