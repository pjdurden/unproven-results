# A one-electron universe never passes through an epoch with no electrons or positrons

- Hypothesis: #30 One-electron universe ([file](../../hypotheses/030-one-electron-universe.md), [Lean](../../formal/H030.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [030-a-one-electron-universe-never-passes-through-an-epoch-with-n-try2.lean](030-a-one-electron-universe-never-passes-through-an-epoch-with-n-try2.lean)

## Result
Suppose some electron or positron exists at time s and some electron or positron exists at a later time u. Then in a one-electron universe, at every time t between s and u, at least one electron or positron exists. Electron and positron matter can never vanish completely and then reappear later. This holds in the fixed inertial frame of `World`, whether the universe has finitely or infinitely many segments, and whether the world line is open or closed.

## How it follows from the hypothesis
1. (`joined_common`) Take two consecutive segments p and q of the zigzag. They meet at one event with a real time τ: either both end there (an electron going forward in time turns back) or both begin there (a positron turns forward). Each segment has birth < death, so τ lies in the closed lifespan of p and in the closed lifespan of q. Consecutive lifespans therefore share a time.
2. (`alive_between`) A particle that exists at times a and b also exists at every time between them, because lifespans are intervals in `EReal`.
3. (`chain_cover`) This step uses induction on the length m of a finite run of segments f 0, …, f m in which each consecutive pair shares a time. Suppose f 0 exists at time s and f m exists at time u. Then every t between s and u, in either order, lies in the lifespan of some f k. In the induction step, τ is the time shared by f m and f (m+1). The time t lies either between s and τ, where the induction hypothesis applies, or between τ and u, where it lies in the lifespan of f (m+1) by step 2.
4. (`chain_case`) Open world line: take the labels a ≤ b of the two given particles. Because the index set I is order-connected, every integer between a and b is a label. `chainSeq` walks from a to b. By step 1, consecutive segments share a time, so step 3 applies.
5. (`cycle_case`) Closed world line: walk from a to b in `ZMod n` along a, a+1, …, a+(b−a).val = b. Each step is a `Joined` pair, so steps 1 and 3 apply.
6. (`main`) The labels come from the bijection `e`. For an open line we start the walk from the smaller label and swap s and u if needed. Step 3 allows either order of times.

## Why the hypothesis is needed
Without the single world line, nothing ties one particle's lifespan to another's. `gapWorld` has two electrons at rest at the origin. One exists during [0,1] and the other during [2,3]. All axioms of `World` hold, but at t = 3/2 no particle exists, so `Result` fails. The hypothesis rules out such a gap because each turning point of the one world line is a single event shared by two consecutive segments. The line runs without a break through every time between any two of its points.

```lean
/-- Particle `p` exists at coordinate time `t` (endpoints included). -/
def AliveAt (w : World) (p : ℕ) (t : ℝ) : Prop :=
  w.birth p ≤ (t : EReal) ∧ (t : EReal) ≤ w.death p

/-- If electrons or positrons exist at times `s ≤ u`, then some electron or positron exists at
every time in between: the universe never passes through an epoch empty of them. -/
def Result (w : World) : Prop :=
  ∀ p ∈ w.particles, ∀ q ∈ w.particles, ∀ s t u : ℝ,
    AliveAt w p s → AliveAt w q u → s ≤ t → t ≤ u → ∃ r ∈ w.particles, AliveAt w r t
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim is the same as `Result`. If some electron or positron exists at time s and some exists at time u ≥ s, then one exists at every time t in between. The remarks that this works for an open or closed line and for finitely or infinitely many segments describe the proof's case split, not a stronger claim. The phrase "electron and positron matter can never vanish completely" is a rewording of the same thing, restricted to between s and u.
- **Not from the wild part.**
  - The proof uses only one feature of the hypothesis: consecutive segments meet at a single event, so their lifespans share a time. The parts of the hypothesis that make it wild are not used. That means "all electrons are the same object", the equal mass and opposite charge built into `Joined`, and the forward/backward reading of electron and positron segments.
  - What remains is basic math. A chain of overlapping intervals covers an interval. Equivalently, if a world line is path-connected, the times it passes through form an interval. This is an intermediate-value or connectedness fact.
  - Any model where the particles form one connected network of events gives the same result. Ordinary QED pair creation and annihilation in a single connected cluster would do, with no claim that the particles are the same object.
  - The `gapWorld` counterexample only shows that `World` puts no connection between particles. It does not show that the one-electron idea matters.
  - The result is also much weaker than what the picture is already known to imply. Every time slice cuts the line many times, and electron and positron crossings must come in equal numbers. Saying that at least one particle exists at each time adds nothing physical.
  - The claim cannot be tested. Our universe has never had an "epoch with no e±" in the observable record, and nobody expects one.
- **Novelty.** The continuity of the zigzag world line, and the fact that it crosses every time slice, are part of the textbook description of Wheeler's and Stueckelberg's picture. Wikipedia says a constant-time slice "would meet the knotted line a great many times", and PBS describes "a single continuous zig-zag line". The result is a weakened, made-precise version of known material.
- **Verdict.** Not worth keeping. The step that does the work is the connectedness of a path, and the hypothesis serves only to supply that the particles form one connected line.

Search used: "one-electron universe Wheeler world line zigzag electrons present at every time slice continuity". Sources:
- [Wikipedia: One-electron universe](https://en.wikipedia.org/wiki/One-electron_universe)
- [PBS Space Time: The One-Electron Universe](https://www.pbs.org/video/the-one-electron-universe-i1nqof)
- [Gizmodo](https://gizmodo.com/what-if-every-electron-in-the-universe-was-all-the-same-5876966)
- [PhysicsForums thread](https://www.physicsforums.com/threads/could-all-electrons-be-just-one-electron-traveling-through-time.285349/)
