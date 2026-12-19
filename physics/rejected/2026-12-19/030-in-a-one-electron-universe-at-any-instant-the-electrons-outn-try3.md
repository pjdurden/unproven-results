# In a one-electron universe, at any instant the electrons outnumber the positrons by at most one

- Hypothesis: #30 One-electron universe ([file](../../hypotheses/030-one-electron-universe.md), [Lean](../../formal/H030.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [030-in-a-one-electron-universe-at-any-instant-the-electrons-outn-try3.lean](030-in-a-one-electron-universe-at-any-instant-the-electrons-outn-try3.lean)

## Result

Fix an inertial frame and any coordinate time t. Take any finite set of electrons that all exist at time t (each created at or before t and annihilated at or after t). Then there is a set of positrons that also exist at time t whose size is at least the size of the electron set minus one. So on every time slice the electron excess is at most one particle. The observed universe has a very large electron excess over positrons, so this is the precise way the single zigzag world line conflicts with observation. Nothing about the result is assumed in `World`: different particles there share no charge, mass or vertex relation.

## How it follows from the hypothesis

1. **Unrolling the line.** Both forms of the hypothesis give an integer-indexed chain (`ChainData`). There is a map f from ℤ to particle labels and an order-convex index set J. f is injective on J and covers every particle, and segment f(i) is `Joined` to f(i+1) whenever both indices lie in J. For an open line, J is the interval I. For a closed line of length n, J = [0, n), and f is the composition of the cast to ZMod n with the equivalence.
2. **Local bookkeeping at a vertex** (`inv_succ`). Define the invariant Inv(p) at time t to mean one of two things: p is a positron whose annihilation is at or after t, or p is an electron created strictly after t. Suppose Inv holds for a segment that is not a positron alive at t. Then Inv holds for the next segment. The argument splits on charge:
   - If the segment is such a positron, it was created after t. Charge reversal makes the next segment an electron, and the meeting is at the shared creation event, so that electron is also created after t.
   - If the segment is such an electron, the next segment is a positron sharing its annihilation event. That event comes after its creation, which comes after t.

   This step uses the wild content directly: charge flips at each joint, electrons are left at annihilation, and positrons are left at creation.
3. **Discrete intermediate value theorem** (`walk`). Suppose Inv holds at index k and fails at index k+m. Then some index l with k ≤ l < k+m is a positron alive at t. The proof is induction on m using step 2.
4. **Between two live electrons lies a live positron.** Let electrons at indices i < j both exist at t. The positron at i+1 shares the electron's annihilation event, which is at or after t, so Inv holds at i+1. Inv fails at j, because j is an electron created at or before t. Step 3 then gives a live positron strictly between i and j, and it lies in J because J is order-convex.
5. **Counting** (`count_between`). Take a finite set of integers where any two members have a point with property Q strictly between them. Then there is a set of Q-points, each lying between members of the set, whose size is at least the set's size minus one. The proof is induction, adding a new maximum each time and pairing it with a fresh witness above the old maximum.
6. **Assembly** (`main`). Pull the electron set back to indices. This loses nothing, because f undoes the pullback. Apply step 5 with Q meaning "a positron alive at t, with index in J", and push forward by f, which is injective on J. This produces the required positrons.

## Why the hypothesis is needed

Take `twoElectrons`: two eternal electrons at rest. Both exist at t = 0, and there are no positrons at all, so 2 ≤ 0 + 1 fails. Without the hypothesis, `World` puts no constraint on charge balance. The bound comes entirely from one line that goes forward in time as an electron and backward as a positron, with charge reversed at each turn.

```lean
/-- `p` exists at coordinate time `t` (endpoints included). -/
def AliveAt (w : World) (p : ℕ) (t : ℝ) : Prop :=
  w.birth p ≤ (t : EReal) ∧ (t : EReal) ≤ w.death p

/-- On every time slice, any finite set of live electrons is matched, up to one, by live
positrons: electrons outnumber positrons at any instant by at most one. -/
def Result (w : World) : Prop :=
  ∀ (t : ℝ) (E : Finset ℕ),
    (∀ p ∈ E, p ∈ w.particles ∧ w.charge p < 0 ∧ AliveAt w p t) →
    ∃ P : Finset ℕ, (∀ p ∈ P, p ∈ w.particles ∧ 0 < w.charge p ∧ AliveAt w p t) ∧
      E.card ≤ P.card + 1
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:

**Match.** The English says the same thing as `Result`. For any time t and any finite set E of electrons alive at t, there is a finite set of positrons alive at t whose size is at least |E| − 1. It does not overclaim. The remark about the observed electron excess is commentary and not part of the claim. Two small points, neither enough to fail the match. Endpoints count as alive, so a particle at its creation or annihilation instant is included. And the claim is stated for finite subsets, which is how it stays meaningful if a time slice holds infinitely many particles.

**From the wild part.** The bound really does depend on the zigzag-line hypothesis. `World` has no charge balance, and `twoElectrons` breaks the bound when the hypothesis is absent. The proof uses the actual content of the hypothesis: charge flips at each joint, an electron hands off at its annihilation, and a positron hands off at its creation. The argument works like a discrete intermediate value theorem: between any two live electrons on the line there must be a live positron. That use is genuine, not decorative.

**Why it isn't worth keeping.**
- **The result is already known, and it is the famous objection to the hypothesis.** When Wheeler proposed the idea in 1940, Feynman's reply was the same problem, that there aren't as many positrons as electrons. Wheeler suggested the missing positrons might be hidden in protons. Feynman tells this in his 1965 Nobel lecture, and the Wikipedia article covers it.
- **The prompt already states it.** The "Status" line says "equal numbers of electrons and positrons are needed on each time slice". So the Lean result formalizes a consequence that was already written down.
- **The mathematics is elementary.** A time-oriented curve that turns back at each vertex crosses a time slice alternately forward and backward. That gives a crossing-count parity, which is folklore geometry.
- **What it adds.** A careful formalization in a frame where the counting assumptions are made explicit, especially that nothing in `World` assumes charge balance. That is a modest contribution, not new physics.
- **Verdict.** Correctly formalized and honestly derived from the hypothesis, but it is a textbook (literally Nobel-lecture) result. It shows the hypothesis conflicts with observation; it doesn't say anything new.

Search run: "Feynman Nobel lecture Wheeler one electron 'as many positrons as electrons'". The exact phrase wasn't in the results; the Wikipedia page confirms the story, and I didn't open the lecture text itself.

Sources:
- [One-electron universe (Wikipedia)](https://en.wikipedia.org/wiki/One-electron_universe)
- [Feynman Nobel Lecture, 1965 (nobelprize.org)](https://www.nobelprize.org/nobel_prizes/physics/laureates/1965/feynman-lecture.html)
- [Feynman Nobel lecture PDF (UW)](https://faculty.washington.edu/seattle/physics541/2012-feynman-diagrams/feynman-nobel.pdf)
