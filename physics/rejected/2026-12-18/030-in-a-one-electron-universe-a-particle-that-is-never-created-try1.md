# In a one-electron universe, a particle that is never created and never annihilated must be the only particle

- Hypothesis: #30 One-electron universe ([file](../../hypotheses/030-one-electron-universe.md), [Lean](../../formal/H030.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [030-in-a-one-electron-universe-a-particle-that-is-never-created-try1.lean](030-in-a-one-electron-universe-a-particle-that-is-never-created-try1.lean)

## Result
If the hypothesis holds, the following is true. Suppose some electron or positron has no creation event (birth = ⊥) and no annihilation event (death = ⊤). Then it is the only particle in the universe: `w.particles = {p}`.

So an eternal, stable electron cannot share the universe with anything. Suppose there is even one other electron or positron anywhere in spacetime. Then every particle has to be created or annihilated at some finite time.

## How it follows from the hypothesis
1. **A join gives both segments a finite endpoint (`joined_left`, `joined_right`).** Say a join links segment `a` to segment `b`. Then either `MeetFuture` holds and both segments die at a common real time `t`, or `MeetPast` holds and both are born at a common real time `t`. A real time is never `⊤` or `⊥`, so neither `a` nor `b` can be eternal.
2. **Closed case.** Here the segments are indexed by `ZMod n`, and every segment `e i` is joined to `e (i+1)`. So every segment has a finite endpoint, and an eternal particle cannot exist. The claim holds trivially.
3. **Open case: the eternal particle has no neighbours.** Here the segments are indexed by an order-connected set `I ⊆ ℤ`. Let `i` be the index of the eternal particle `p`.
   - If `i+1 ∈ I`, then `p` is joined to a successor, which contradicts step 1 (left form).
   - If `i-1 ∈ I`, then a predecessor is joined to `p`, which contradicts step 1 (right form).
4. **Then `I = {i}`.** Since `I` is order-connected, any index `j > i` in `I` would force `i+1 ∈ I`. Likewise, any `j < i` would force `i-1 ∈ I`. Both are excluded by step 3, so `i` is the only index.
5. **So `p` is the only particle.** The bijection `e` covers every particle `q`, and `e.symm q` is an index in `I`, so it must equal `i`. Therefore `q = e i = p`.

## Why the hypothesis is needed
Take `twoElectrons`: two eternal electrons at rest, with labels 0 and 1. Electron 0 has birth `⊥` and death `⊤`, yet the universe also contains electron 1. So the Result fails there.

The physics behind this: in an ordinary universe, eternal particles can coexist freely. The single zigzagging world line is what forbids it. Every turn of the line in time is a creation or annihilation event at a finite time. A segment with no such event has no turn to connect it to the rest of the line, so it must be the whole line.

```lean
/-- A particle that is never created and never annihilated. -/
def Eternal (w : World) (p : ℕ) : Prop := w.birth p = ⊥ ∧ w.death p = ⊤

/-- Any particle that exists forever, with no creation and no annihilation event,
is the only particle in the universe. -/
def Result (w : World) : Prop :=
  ∀ p ∈ w.particles, w.birth p = ⊥ → w.death p = ⊤ → w.particles = {p}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **Match.** The English statement says the same thing as `Result`: if p is in w.particles with birth p = ⊥ and death p = ⊤, then w.particles = {p}. The extra sentence "if there is another particle, every particle has to be created or annihilated" is just the contrapositive of the same statement. It claims nothing more.
- **Not from the wild part. It is an artifact of the definitions.** The proof uses one feature of the hypothesis: by the definition of `Joined`, two linked segments share a vertex at a *real* time. That rule is built into the model, not something the physics forces.
  - The rest of the proof is plain bookkeeping on an order-connected subset of ℤ. A segment with no endpoints can't be linked to any neighbour, so the chain has length 1.
  - Physically this is a tautology. A single connected line made of segments joined end to end can't contain a segment with no ends unless that segment is the whole line. The same is true of any polygonal path or graph component. It says nothing about electrons, charge, time reversal or Wheeler's idea in particular.
  - The theorem never uses the content that makes the hypothesis "wild": the charge flip, equal mass, which way the line runs in time, timelike paths, or local finiteness.
  - It also doesn't touch the hypothesis's real problem, the matter–antimatter imbalance. In ordinary QED there are no eternal free electrons once you include creation and annihilation, so the result says nothing about our universe either.
  - In short, this is a near-restatement of what "connected chain" means, so not worth keeping.
- **Novelty.** I ran one web search on the one-electron universe, zigzag world lines and eternal electrons. It found no explicit statement of "an eternal segment must be the only particle". That is not surprising: the statement is too trivial for anyone to write down. The literature focuses on the problem of equal electron and positron numbers instead. Sources: [Wikipedia: One-electron universe](https://en.wikipedia.org/wiki/One-electron_universe), [IFLScience](https://www.iflscience.com/the-strange-theory-that-there-is-only-one-electron-in-the-universe-73818), [Gizmodo](https://gizmodo.com/what-if-every-electron-in-the-universe-was-all-the-same-5876966), [Physics Forums](https://www.physicsforums.com/posts/7311534/).
- **Verdict:** discard.
