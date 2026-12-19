# In a one-electron universe, an eternal particle must be the only particle

- Hypothesis: #30 One-electron universe ([file](../../hypotheses/030-one-electron-universe.md), [Lean](../../formal/H030.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [030-in-a-one-electron-universe-an-eternal-particle-must-be-the-o-try2.lean](030-in-a-one-electron-universe-an-eternal-particle-must-be-the-o-try2.lean)

## Result
Suppose some electron or positron is never created and never annihilated: its birth is `⊥` and its death is `⊤`. Then it is the only particle in the universe. In the formal model, the particle set equals `{p}`.

Ordinary physics allows a stable electron that exists forever alongside any number of other particles. Under Wheeler's hypothesis it does not. One eternal electron with no creation or annihilation event forces the universe to contain nothing else.

## How it follows from the hypothesis
1. **Joining requires a finite event at both ends** (`joined_left_eternal`, `joined_right_eternal`). Suppose `Joined w p q` holds. If `p` is an electron, `p` and `q` die at a common real time `t`. If `p` is a positron, they are born at a common real time `t`. Either way, both `p` and `q` have a birth or a death at a real time. A particle with birth `⊥` and death `⊤` has neither, because a real number is never `⊥` or `⊤` in `EReal`. So an eternal particle cannot be joined to anything, as predecessor or as successor.
2. **Closed line.** If the segments are indexed by `ZMod n`, every segment `e i` is joined to its successor `e (i+1)`. Take the eternal particle as `e i`. Step 1 rules out that join, so this case is impossible.
3. **Open line.** Let `i` be the eternal particle's index and `j` the index of any other particle `x`. If `j < i`, the index set is order-connected, so `i - 1` is also an index. Segment `i - 1` is then joined to segment `i`, which step 1 rules out. If `i < j`, then `i + 1` is an index, and segment `i` is joined to `i + 1`, which is also ruled out. So `j = i`. Since the indexing is a bijection, `x = p`.
4. So the particle set is exactly `{p}`.

## Why the hypothesis is needed
The world `twoElectrons` has two eternal electrons at rest at distinct points. It satisfies every axiom of `World`. Particle 0 is eternal, yet particle 1 also exists, so `Result` fails. Without the single zigzag line, nothing stops an eternal particle from sharing the universe with others.

The step that does the work is the hypothesis's own physical content: consecutive segments must meet at an actual creation or annihilation event in spacetime (`MeetFuture`/`MeetPast`). The charge-flip and mass rules in `Joined` play no part in the proof.

```lean
/-- If some particle is never created and never annihilated, it is the only particle. -/
def Result (w : World) : Prop :=
  ∀ p ∈ w.particles, w.birth p = ⊥ → w.death p = ⊤ → w.particles = {p}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **Match.** `Result` says that if a particle p exists, has birth ⊥ and has death ⊤, then the particle set is exactly {p}. The English claim says the same thing, read under the hypothesis. It also correctly treats "never created and never annihilated" as meaning birth = ⊥ and death = ⊤. It adds nothing beyond that.
- **From the wild part.** Strictly, the proof does use the hypothesis. The two-electron world shows the result fails without it. But it uses the hypothesis only as the bare definition of a chain, not for its physical content.
  - The hypothesis says consecutive segments share a creation or annihilation event at a real (finite) time. That is just "the line has turning points."
  - The result says that a segment with no endpoints cannot be next to any other segment in the chain, so the chain is that one segment. In graph terms: in a path whose edges must share endpoints, an edge with no endpoints is the whole path.
  - In physics terms: if the single world line never turns, it is just one straight-running electron. That restates the meaning of "one zigzagging line" rather than deriving anything from it.
  - The parts of the idea that actually make it wild play no role, as the write-up itself admits: the identity of mass, the charge reversal, and the requirement for equal numbers of electrons and positrons on every time slice.
  - The only case the result allows is the degenerate one already used as the existence witness (`oneElectron`). So in effect it says "the trivial model is the only model with an eternal segment," which is close to a special case of the definition.
  - No physical claim follows that anyone could check. The result says nothing about our universe, where an electron's history is unknown and the electron/positron imbalance already rules the hypothesis out.
  - Since I'm unsure at best, the instruction says to answer NO.
- **Novelty.** I ran one search: "one-electron universe Wheeler world line eternal electron no pair creation only particle." It turned up the standard background: [Wikipedia: One-electron universe](https://en.wikipedia.org/wiki/One-electron_universe), [wikiwand: One electron](https://www.wikiwand.com/en/articles/One-electron), Kassandrov's "unique worldline" algebrodynamics papers ([arXiv:1211.7002](https://arxiv.org/pdf/1211.7002), [arXiv:1402.6158](https://arxiv.org/pdf/1402.6158), [arXiv:2309.14375](https://arxiv.org/pdf/2309.14375)), and [Tokyo Wheeler (arXiv:1905.05988)](https://arxiv.org/pdf/1905.05988). None of these states this exact lemma. It is too trivial to be written down: in the standard picture, every boundary between segments is a pair-creation or annihilation vertex. So the result is NOT FOUND, but obvious. **Verdict: don't keep it.**
