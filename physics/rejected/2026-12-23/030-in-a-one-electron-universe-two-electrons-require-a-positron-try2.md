# In a one-electron universe, two electrons require a positron that is pair-created and later pair-annihilated

- Hypothesis: #30 One-electron universe ([file](../../hypotheses/030-one-electron-universe.md), [Lean](../../formal/H030.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [030-in-a-one-electron-universe-two-electrons-require-a-positron-try2.lean](030-in-a-one-electron-universe-two-electrons-require-a-positron-try2.lean)

## Result
Take a world with two distinct electrons p and r. Then there is a positron q with all of the following properties:
- q is created at an event (B, y) together with an electron c. The two have opposite charges and equal masses.
- q is destroyed at an event (T, x) together with an electron a. The two have opposite charges and equal masses.
- p is one of these two electrons: p = a or p = c.
- The creation comes first, B < T.
- The annihilation event lies strictly inside the future light cone of the creation event: |x − y| < T − B.

In plain terms, a universe with more than one electron must contain both pair creation and pair annihilation. Every electron takes part in one of them. The same positron links a creation to a later annihilation, and the two events are causally connected.

## How it follows from the hypothesis
1. **Vertex lemma (`zigzag_vertex`).** Suppose an electron a is joined to q, and q is joined to c. Joining flips the charge, so q is a positron. Since a is an electron, the join a→q must be a meeting in the future: a and q die at the same event (T, x), with opposite charges and equal masses. Since q is a positron, the join q→c must be a meeting in the past: q and c are born at the same event (B, y). So c is an electron with the same mass as q. The positron q lives from B to T, so B < T. Because q's trajectory is timelike, |pos q B − pos q T| < T − B. Both endpoints are shared with a and c, so this gives |x − y| < T − B.
2. **Open line, case index(p) < index(r).** The index set is order-connected, so index(p)+1 is a valid index. That segment is not r, because r would then be a positron. So index(p)+2 ≤ index(r) is valid as well. Applying step 1 to the segments p, p+1, p+2 makes p the annihilation partner.
3. **Open line, case index(r) < index(p).** The same argument runs backwards: index(p)−1 and index(p)−2 are valid indices. Segment p−2 is an electron, because the charge flips twice. Step 1 then makes p the creation partner.
4. **Closed line.** The segments after p are always i+1 and i+2 in ZMod n, so step 1 applies directly with p = a.

## Why the hypothesis is needed
`twoElectrons` is a valid `World`: two eternal electrons at rest. Neither particle has a finite death, so no pair annihilation happens anywhere and Result fails. The conclusion comes entirely from the zigzag structure. Two electrons on one line must be connected through a backward-running segment, and that segment can only be a positron, which begins at a creation vertex and ends at an annihilation vertex.

```lean
/-- `a` (an electron) and `q` are annihilated together at time `T`, at one point,
with opposite charges and equal masses. -/
def PairAnnihilation (w : World) (a q : ℕ) (T : ℝ) : Prop :=
  w.charge a < 0 ∧ w.charge q = -w.charge a ∧ w.mass q = w.mass a ∧
    w.death a = (T : EReal) ∧ w.death q = (T : EReal) ∧ w.pos a T = w.pos q T

/-- `q` and `c` (an electron) are created together at time `B`, at one point,
with opposite charges and equal masses. -/
def PairCreation (w : World) (q c : ℕ) (B : ℝ) : Prop :=
  w.charge c < 0 ∧ w.charge q = -w.charge c ∧ w.mass q = w.mass c ∧
    w.birth q = (B : EReal) ∧ w.birth c = (B : EReal) ∧ w.pos q B = w.pos c B

def Result (w : World) : Prop :=
  ∀ p r : ℕ, p ∈ w.particles → r ∈ w.particles → w.charge p < 0 → w.charge r < 0 → p ≠ r →
    ∃ (a q c : ℕ) (B T : ℝ), a ∈ w.particles ∧ q ∈ w.particles ∧ c ∈ w.particles ∧
      (p = a ∨ p = c) ∧ PairAnnihilation w a q T ∧ PairCreation w q c B ∧
      B < T ∧ ‖w.pos a T - w.pos c B‖ < T - B
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim says what Result says. "There is a positron q" follows from charge q = −charge c with c < 0. "p is a or c", B < T, and the strict light-cone inequality all appear literally in Result. "Every electron takes part in one of them" is fair, because Result quantifies over every electron p that has some distinct electron r. Nothing in the English claims more than Result.
- **From the wild part.** No. Result does depend on the hypothesis, since `twoElectrons` shows it fails without it. But the dependence comes from definitions, not from the physics. `Joined` builds the Wheeler–Stueckelberg vertex picture directly into the model: charge flips at each join, mass is kept, electron joins are future meetings and positron joins are past meetings. Result just unfolds that definition twice. Between any two electrons on the line there is an electron→positron→electron stretch, which in Wheeler's own picture is pair creation followed by annihilation. The light-cone part, ‖x − y‖ < T − B, comes from the `subluminal` modelling assumption applied to the positron segment, not from the one-electron idea. The vertex lemma is a three-step unpacking of `Joined`, and the open/closed case split is bookkeeping over the index set. It never touches the physically wild content, and it does not test the known problem the hypothesis has (electron/positron counts per time slice versus a universe dominated by electrons). It is a restatement of what "zigzag world line" means.
- **Novelty.** Known. In the original Wheeler–Feynman–Stueckelberg picture, the backward segments of the zigzag are positrons and the turning points are pair annihilation and pair creation. Stueckelberg independently gave a "zigzag world line description of pair annihilation", and Feynman's 1949 "Theory of Positrons" made the backward-segment reading standard. The added detail, that the two vertices are timelike-separated, follows at once from the positron's worldline being timelike. I found no source stating it as a separate result, but it is not a new physical claim.
- **Search:** "Wheeler one-electron universe zigzag world line pair creation annihilation turning points positron backward in time Feynman Nobel lecture".
- **Sources:** [Wikipedia: One-electron universe](https://en.wikipedia.org/wiki/One-electron_universe), [Feynman Nobel Lecture 1965](https://www.nobelprize.org/nobel_prizes/physics/laureates/1965/feynman-lecture.html), [Feynman 1947 letter, arXiv 2408.15070](https://arxiv.org/html/2408.15070v2), [Physics Forums thread](https://www.physicsforums.com/posts/7311534/)
- **Verdict:** not worth keeping. It is a correct formalization of a definitional consequence that is already in the literature.
