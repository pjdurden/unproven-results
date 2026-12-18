# In a one-electron universe, a particle that has always existed and always will is the only particle

- Hypothesis: #30 One-electron universe ([file](../../hypotheses/030-one-electron-universe.md), [Lean](../../formal/H030.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [030-in-a-one-electron-universe-a-particle-that-has-always-existe-try3.lean](030-in-a-one-electron-universe-a-particle-that-has-always-existe-try3.lean)

## Result
Suppose a universe is one-electron in Wheeler's sense. If it contains even one particle (electron or positron) that was never created and is never annihilated, then that particle is the whole universe: no other electron or positron exists at any time. Also, a closed (cyclic) one-electron universe cannot contain such a particle at all.

Stable electrons that have always existed are the ordinary picture of matter. Under Wheeler's hypothesis, though, even one truly everlasting segment empties the rest of the universe.

## How it follows from the hypothesis
1. Lemma `joined_not_eternal`. If a segment `a` is joined to the next segment `b`, then the two segments share a real, finite event. That event is either their common annihilation (when `a` is an electron) or their common creation (when `a` is a positron). Either way, `a` has a finite birth or a finite death, and so does `b`. So neither `a` nor `b` is eternal. A segment with birth `⊥` and death `⊤` cannot sit on either side of a junction.
2. Let `p` be an eternal particle and `q` any particle. Suppose `q ≠ p`.
3. **Open line.** Take the integer labels `i` of `p` and `j` of `q`. They differ because the labelling is a bijection.
   - If `i < j`, then `i + 1` lies in the index interval because it is order-connected. So `p` is joined to its successor, and step 1 gives a contradiction.
   - If `j < i`, then `i - 1` lies in the interval. So the predecessor of `p` is joined to `p`, which again contradicts step 1.
4. **Closed line.** Every segment has a successor, so `p` is joined to `e (i+1)`. Step 1 rules this out directly, even when the loop has length 1. So no closed one-electron universe has an eternal particle.
5. So every particle equals `p`.

## Why the hypothesis is needed
`twoElectrons` contains two electrons at rest that are eternal (birth `⊥`, death `⊤`). It is a valid `World`, and electron `0` is eternal, but electron `1` also exists. So `Result` fails there. The only thing that rules out such configurations is the claim that every particle is a segment of one line, with each pair of neighbours sharing a finite creation or annihilation event.

```lean
/-- `p` was never created and is never annihilated. -/
def Eternal (w : World) (p : ℕ) : Prop :=
  w.birth p = ⊥ ∧ w.death p = ⊤

/-- An eternal particle is the only particle in the universe. -/
def Result (w : World) : Prop :=
  ∀ p ∈ w.particles, Eternal w p → ∀ q ∈ w.particles, q = p
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English says more than `Result` does. `Result` only says that if a particle is eternal, every particle equals it. The English adds that "a closed (cyclic) one-electron universe cannot contain such a particle at all." That claim is not in `Result`. The lemma `joined_not_eternal` would support it, but the stated Result leaves it out. The phrase "no other electron or positron exists at any time" is fair. So it fails because of the extra claim.
- **FROM_WILD:** This is nearly true by definition, and the hypothesis is used in a trivial way. `Joined` is written so that the two neighbours share a finite (real-valued) death or birth event. So "an eternal segment cannot be joined to anything" follows at once from how the junction is encoded, not from Wheeler's physical idea. The rest is bookkeeping. In an order-connected chain of integers, or a cycle of length ≥ 1, an element with no neighbours must be the only one. That is just "a connected path graph with an isolated vertex has one vertex", which is standard combinatorics. The physics is decorative. Zigzagging in time, charge reversal and the equal-mass condition play no role. Any "single chain whose links need a shared finite endpoint" gives the same theorem. The result also says nothing new about the real objection, which is that each time slice needs equal numbers of electrons and positrons.
- **NOVELTY:** Wheeler's picture already says the electrons and positrons are segments of one line, joined at pair creation and annihilation events. A segment that is never created or annihilated has no turning point, so it is the whole line. That is folklore in every description of the idea ("a single worldline with two endpoints"). I found no paper stating it as a theorem, but there is nothing to state. I'm marking it KNOWN because it is a direct reading of the hypothesis, not a new result.
- **Searches:** "one-electron universe eternal electron never annihilated only particle zigzag world line endpoints". Results described the zigzag, its turning points at pair events, and the equal-counts-per-slice objection. None treated the eternal-segment point as a separate result, which fits it being trivial.

Verdict: don't keep it. It mostly restates the definition of `Joined`, and the English overclaims.

Sources:
- [One-electron universe (Wikipedia)](https://en.wikipedia.org/wiki/One-electron_universe)
- [PhysicsForums: The One Electron Universe suggested by Wheeler](https://www.physicsforums.com/posts/7311534/)
- [IFLScience: The strange theory that there is only one electron](https://www.iflscience.com/the-strange-theory-that-there-is-only-one-electron-in-the-universe-73818)
- [Gizmodo: What if every electron was the same](https://gizmodo.com/what-if-every-electron-in-the-universe-was-all-the-same-5876966)
