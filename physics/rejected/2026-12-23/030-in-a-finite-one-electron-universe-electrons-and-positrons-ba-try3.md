# In a finite one-electron universe, electrons and positrons balance to within one on every time slice

- Hypothesis: #30 One-electron universe ([file](../../hypotheses/030-one-electron-universe.md), [Lean](../../formal/H030.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [030-in-a-finite-one-electron-universe-electrons-and-positrons-ba-try3.lean](030-in-a-finite-one-electron-universe-electrons-and-positrons-ba-try3.lean)

## Result
Take a universe with finitely many electrons and positrons, counted the way an ordinary observer would count them. Suppose every one of them is a segment of a single zigzagging world line. Then at every instant t, the number of electrons present and the number of positrons present differ by at most one. A particle counts as present at t if it was created strictly before t and is annihilated at t or later.

Nothing in the model counts particles at a given time. It only says that the line joins pieces of world line at events. There are no time slices built in, and no rule that electrons and positrons are created or destroyed in pairs.

## How it follows from the hypothesis
1. **Direction of travel.** Fix a time t. Give each segment p an entry time and an exit time, in the order the line runs through it. The line enters an electron at its birth and leaves it at its death. It enters a positron at its death and leaves it at its birth. Let `inT p` be 1 if the entry time is at or after t, and 0 otherwise. Define `outT p` the same way using the exit time. Both are 0 or 1 (`inT_bounds`, `outT_bounds`).
2. **Joins connect each exit to the next entry.** Suppose the line passes from p to q (`Joined`). If p is an electron, the two end at the same event and q is a positron. If p is a positron, they begin at the same event and q is an electron. Either way, p's exit time equals q's entry time, so `outT p = inT q` (`joined_out_in`).
3. **Each segment contributes its sign at t.** Since birth comes before death, `outT p - inT p` is +1 exactly when p is an electron present at t. It is -1 exactly when p is a positron present at t, and 0 otherwise (`contrib`).
4. **Counting.** Summing step 3 over all particles gives #electrons(t) - #positrons(t) = Σ (outT - inT) (`ncard_eq_sum`, `diff_eq`).
5. **Telescoping along the line.**
   - Open line: the index set is a finite, order-connected set of integers. So it is an interval a, a+1, ..., a+n, where a is its least element and a+n its greatest (`lineSum`). By step 2 the sum telescopes to `outT(last) - inT(first)` (`tele`). By step 1 this lies in [-1, 1].
   - Closed line, labelled by ZMod n: by step 2 the sum becomes Σ (inT(i+1) - inT(i)). Shifting the index by one shows this is exactly 0.
6. Steps 4 and 5 together give |#electrons(t) - #positrons(t)| ≤ 1 (`main`).

## Why the hypothesis is needed
The model has no pair-creation law and does not link particles to each other. In `twoElectrons`, two eternal electrons at rest satisfy every axiom of `World`. At t = 0 that universe has two electrons and no positrons. Since 2 > 0 + 1, Result fails (`needs`). The balance comes only from requiring every particle to be one stretch of a single line. Then each time the line crosses the slice forward as an electron, it must cross back as a positron. The only exception is the line's net passage from one end to the other.

```lean
/-- Electrons present at time `t`: created strictly before `t`, annihilated at `t` or later. -/
def electronsAt (w : World) (t : ℝ) : Set ℕ :=
  {p | p ∈ w.particles ∧ w.charge p < 0 ∧ w.birth p < (t : EReal) ∧ (t : EReal) ≤ w.death p}

/-- Positrons present at time `t`, with the same convention. -/
def positronsAt (w : World) (t : ℝ) : Set ℕ :=
  {p | p ∈ w.particles ∧ 0 < w.charge p ∧ w.birth p < (t : EReal) ∧ (t : EReal) ≤ w.death p}

/-- In a universe with finitely many particles, on every time slice the electron and
positron counts differ by at most one. -/
def Result (w : World) : Prop :=
  w.particles.Finite → ∀ t : ℝ,
    ((electronsAt w t).ncard : ℤ) ≤ (positronsAt w t).ncard + 1 ∧
    ((positronsAt w t).ncard : ℤ) ≤ (electronsAt w t).ncard + 1
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim says the same thing as `Result`: with finitely many particles, on every time slice the electron and positron counts differ by at most one. It also gives the same presence convention (created strictly before t, annihilated at t or later). It claims nothing extra.
- **From the wild part: no.** The hypothesis is genuinely used (the `twoElectrons` example shows the result fails without it), but what follows is not a new consequence. The proof reduces to a standard fact: when one continuous oriented curve crosses a hyperplane, its signed crossings add up to the net displacement of its endpoints, which is 0, +1 or −1. The modelling choices make this nearly automatic. `Joined` builds in that charge reverses at every vertex and that a turn forward in time happens at a death and a turn backward at a birth. Each electron is then a forward crossing and each positron a backward one, so the sum telescopes. More importantly, the result is the hypothesis's own Status line ("equal numbers of electrons and positrons are needed on each time slice"), restated in Lean and tightened to "within one" for a finite open line. Deriving the standard objection that the source already prints is a restatement, not a consequence that depends on the wild idea. My instructions say to answer NO when unsure, and this case leans NO anyway.
- **Novelty: known.** This is Feynman's 1940 objection to Wheeler. In the Nobel lecture Feynman recalls telling Wheeler there aren't as many positrons as electrons, and Wheeler answering that they might be hidden in protons. Wikipedia's article states the same imbalance argument.
- **Minor points.** The finiteness assumption hides the interesting case: an infinite open line could in principle produce an unbounded imbalance. The model also doesn't deal with simultaneous vertices or with how the line behaves at ±∞. The formalization is clean, but it contributes no physics beyond the textbook objection. Not worth keeping.
- **Searches.** One web search: "Feynman Nobel lecture Wheeler one electron 'as many positrons as electrons'". That exact phrase didn't turn up. I'm quoting the "aren't as many positrons" wording from memory of the lecture; the search confirmed the lecture's positron-count exchange and Wheeler's protons reply. The wording can be checked in the lecture links below.

Sources:
- [One-electron universe (Wikipedia)](https://en.wikipedia.org/wiki/One-electron_universe)
- [Feynman Nobel Lecture (nobelprize.org)](https://www.nobelprize.org/nobel_prizes/physics/laureates/1965/feynman-lecture.html)
- [Feynman Nobel Lecture PDF (UW mirror)](https://faculty.washington.edu/seattle/physics541/2012-feynman-diagrams/feynman-nobel.pdf)
- [same electron (U. Toledo)](https://astro1.panet.utoledo.edu/~ljc/same_electron.html)
