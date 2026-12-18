# In a one-electron universe, two electrons never exist at the same instant without a positron also existing

- Hypothesis: #30 One-electron universe ([file](../../hypotheses/030-one-electron-universe.md), [Lean](../../formal/H030.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [030-in-a-one-electron-universe-two-electrons-never-exist-at-the-try2.lean](030-in-a-one-electron-universe-two-electrons-never-exist-at-the-try2.lean)

## Result
Take any instant t of coordinate time, and say a particle exists at t if t lies between its creation and annihilation, endpoints included. If two different electrons both exist at t, then at least one positron also exists at t.

In other words, there is no moment at which the universe holds only matter in the form of two or more electrons. Every slice of time that contains more than one electron must also contain antimatter. Our present universe has very many electrons at the same instant and almost no positrons, so it breaks this rule at every moment.

## How it follows from the hypothesis
1. **The sign rule at each link.** Suppose segment k is joined to segment k+1. The charge flips, and the meeting rule depends on the sign of segment k:
   - If segment k is an electron, segment k+1 is a positron, and the two are annihilated at the same real event (`MeetFuture`).
   - If segment k is a positron, segment k+1 is an electron, and the two are created at the same real event (`MeetPast`).
2. **The walking lemma (`positron_between`).** Take segments indexed by an order-connected set of integers. Suppose segment i is an electron that is annihilated at or after t, and some later segment j > i is created at or before t. Then some segment k between them is a positron that exists at t. The proof is by induction on an upper bound for j - i:
   - Segment i+1 is a positron. It dies at the same moment as electron i, so it dies at or after t.
   - If it was born at or before t, it exists at t and we are done.
   - If not, it was born after t. In that case j ≠ i+1, because segment j was created at or before t, so segment i+2 exists in the chain.
   - Segment i+2 is an electron created at the same event as positron i+1, so after t. Since creation comes before annihilation (`birth_lt_death`), it also dies after t.
   - Segment i+2 cannot be segment j, since j was created at or before t. So i+2 < j, and the induction hypothesis applies to the pair (i+2, j).
3. **Open line.** Pull back the two electrons p and q to integer indices. The indices differ because `e` is a bijection. Order them so the earlier index comes first. The earlier electron exists at t, so it dies at or after t. The later one exists at t, so it was born at or before t. Step 2 then gives a positron that exists at t.
4. **Closed loop.** Lift the cyclic index to ℤ through the cast ℤ → ZMod n, so the links hold for every integer k. Choose an integer index i0 for p. Then pick an index for q of the form j0 + n(m+1), with m large enough that this index exceeds i0. Adding a multiple of n does not change the segment, since n = 0 in ZMod n. Step 2 applies on all of ℤ.

## Why the hypothesis is needed
Take the world `twoElectrons`: two eternal electrons at rest. At t = 0 both exist, and there is no positron at all, so Result fails. Ordinary physics has no reason to forbid this.

The result depends on the parts of Wheeler's picture that make it wild:
- the flip of charge between consecutive segments;
- the rule that electrons are traversed forward and positrons backward in time, which is what makes electrons share their annihilation event and positrons share their creation event;
- the ordering of creation before annihilation.

Together these force the zigzag line to cross any time slice going backward between any two forward crossings.

```lean
/-- `p` exists at coordinate time `t` (creation and annihilation instants included). -/
def AliveAt (w : World) (p : ℕ) (t : ℝ) : Prop :=
  w.birth p ≤ (t : EReal) ∧ (t : EReal) ≤ w.death p

/-- Whenever two distinct electrons exist at the same instant, some positron exists then too. -/
def Result (w : World) : Prop :=
  ∀ t : ℝ, ∀ p ∈ w.particles, ∀ q ∈ w.particles, p ≠ q →
    w.charge p < 0 → w.charge q < 0 → AliveAt w p t → AliveAt w q t →
    ∃ r ∈ w.particles, 0 < w.charge r ∧ AliveAt w r t
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim says Result exactly: at any coordinate time t, if two different electrons exist at t (endpoints included), then some positron exists at t. The sentence about our present universe breaking this rule is commentary, not part of the claim. One wording point: "two electrons never exist at the same instant without a positron" means "two or more", which is what Result's "two distinct" quantifier says. No overreach.
- **From the wild part.** The result really does depend on Wheeler's structure. It needs three things: the charge flips between consecutive segments; electrons share their annihilation event and positrons share their creation event (the forward/backward traversal); and every segment is created before it is annihilated. Together these force the line to cross time slice t going backward, as a positron, between any two forward crossings, which are the electrons. The counterexample `twoElectrons` shows the result does not follow from the modelling assumptions alone. The hypothesis is not used trivially or only through an instance. The theorem also covers infinite open chains and closed loops, so it is not a special case of something already given.
- **Novelty.** This is the classic objection to Wheeler's idea, in a weaker form. Feynman told Wheeler there aren't as many positrons as electrons, and Wheeler suggested the missing positrons might be hidden in protons. That exchange is recounted around Feynman's 1965 Nobel lecture. The hypothesis's own "Status" line says the same thing ("equal numbers of electrons and positrons are needed on each time slice"). Result is strictly weaker than that statement: "≥1 positron whenever ≥2 electrons" against the exact count. The only new part is a rigorous classical, Minkowski-frame proof covering open, infinite and cyclic chains. That is useful as a check that the formalization behaves correctly, but it is not a new physics result.
- **Verdict.** It is a correct and faithful formalization of a consequence everyone already knew. Keep it only as a sanity check or teaching example, not as a discovery.
- **Searches.** One standard web search: "Feynman Nobel lecture Wheeler one electron 'as many positrons as electrons'". Sources: [Wikipedia: One-electron universe](https://en.wikipedia.org/wiki/One-electron_universe); [Feynman Nobel lecture (nobelprize.org)](https://nobelprize.org/prizes/physics/1965/feynman/lecture); [Feynman lecture PDF (UW)](https://faculty.washington.edu/seattle/physics541/2012-feynman-diagrams/feynman-nobel.pdf); [Dommelen, account of the Wheeler–Feynman exchange](https://web1.eng.famu.fsu.edu/~dommelen/quantum/style_a/story.html). I could not find the exact "not as many positrons" wording in the official Nobel text itself; it came from the secondary account.
