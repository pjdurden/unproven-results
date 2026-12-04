# Any third-order interference can be seen by switching three single slits on and off while a fixed set of other slits stays open

- Hypothesis: #10 Genuine third-order interference ([file](../../hypotheses/010-genuine-third-order-interference.md), [Lean](../../formal/H010.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [010-any-third-order-interference-can-be-seen-by-switching-three-try2.lean](010-any-third-order-interference-can-be-seen-by-switching-three-try2.lean)

## Result
Suppose a multi-slit world has genuine third-order interference between some three disjoint groups of slits, at some detector pixel. Then you can find three distinct individual slits i, j, k and a fixed "background" set D of other open slits for which the eight-term third-order sum is nonzero at that pixel:

P(D+i+j+k) − P(D+i+j) − P(D+i+k) − P(D+j+k) + P(D+i) + P(D+j) + P(D+k) − P(D) ≠ 0.

Here D+i means "the slits in D plus slit i". The hypothesis allows each path to be a coarse bundle of slits. The result says the effect can always be traced to a protocol that changes only three single slits. Real three-slit tests (Sinha et al.) work exactly this way: they block and unblock single slits. So the result says that such single-slit tests are complete, provided the background D may be nonempty.

The converse also holds and is proved below. The eight-term quantity equals I3(D+i, j, k) − I3(D, j, k). So Result and Hypothesis are equivalent. This means the single-slit-with-background test detects third-order interference exactly when it exists.

The background cannot be dropped in general. Take 4 slits and P(S) = 1 when S contains all four slits, 0 otherwise. Every background-free single-slit triple gives 0, but D = {3} with i, j, k = 0, 1, 2 gives 1. This example is a hand check only; it is not in the Lean files.

## How it follows from the hypothesis
1. Define the finite-difference operator dif X g (E) = g(E ∪ X) − g(E). For disjoint A, B, C and P(∅) = 0, Sorkin's I3(A,B,C) is exactly dif A (dif B (dif C P)) evaluated at ∅ (`I3_dif`). The single-slit background quantity is dif {i} (dif {j} (dif {k} P)) at D (`dif_bg`).
2. Two algebraic rules hold for any g. The order of differences does not matter (`dif_comm`, `dif_comm_fun`). And a difference over insert a X splits into a difference over X at background E plus a, plus a single-slit difference at E (`dif_insert`).
3. The general step (`gen`): suppose single-slit differences of g vanish at every allowed background. Then by induction on X, every set difference of g vanishes at every allowed background. The `insert` step uses rule 2, and the background grows by one slit at each step.
4. Assume for contradiction that every single-slit background quantity is zero. Apply step 3 three times, using commutativity to move the variable being inducted on to the outermost position each time: first to C (`st1`), then to B (`st2`), then to A (`st3`). This shows dif A (dif B (dif C P)) vanishes at every background disjoint from A, B, C (`all_zero`).
5. Take the background ∅. Step 1 then gives I3(A,B,C) = 0 at the pixel, which contradicts the hypothesis.

## Why the hypothesis is needed
In the dark world `w0` no particle is ever detected, so every background single-slit third-order sum is 0 and Result fails (`needs`). Result is also not automatic for valid worlds in general: by `reverse` it holds only in worlds that have genuine third-order interference.

```lean
/-- Third-order interference among three single slits `i, j, k`, measured while the
slits in `D` are held open as a fixed background in all eight configurations. -/
def bgI3 (w : World) (D : Finset (Fin w.nPaths)) (i j k : Fin w.nPaths)
    (o : Fin w.nOut) : ℝ :=
  w.prob (D ∪ {i} ∪ {j} ∪ {k}) o - w.prob (D ∪ {i} ∪ {j}) o - w.prob (D ∪ {i} ∪ {k}) o
    - w.prob (D ∪ {j} ∪ {k}) o + w.prob (D ∪ {i}) o + w.prob (D ∪ {j}) o
    + w.prob (D ∪ {k}) o - w.prob D o

/-- Some three distinct individual slits, toggled on top of a fixed background of other
open slits, show nonzero third-order interference at some detector pixel. -/
def Result (w : World) : Prop :=
  ∃ (D : Finset (Fin w.nPaths)) (i j k : Fin w.nPaths) (o : Fin w.nOut),
    i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ i ∉ D ∧ j ∉ D ∧ k ∉ D ∧ bgI3 w D i j k o ≠ 0
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The headline sentence fits Hypothesis → Result, but the English claims more than the Lean `Result` states.
  - (a) It says the eight-term sum is nonzero "at that pixel", meaning the same pixel as in the hypothesis. `Result` only says some pixel o exists.
  - (b) It says Result and Hypothesis are equivalent ("so Result and Hypothesis are equivalent… detects third-order interference exactly when it exists"). The converse is not part of the stated Result.
  - (c) It says the background "cannot be dropped in general" and backs this with a 4-slit example it admits is not formalized. I checked the example by hand and it is correct: A = {0,3}, B = {1}, C = {2} gives I3 = 1, and every background-free singleton triple gives 0. It is still unproved in Lean.
  - (d) The claims that real experiments are "complete" are interpretation, not part of Result.
- **FROM_WILD:** The theorem is pure combinatorics of set functions. It uses no physics.
  - Hypothesis says a third-order mixed finite difference over disjoint blocks is nonzero. Result says a third-order single-element finite difference is nonzero at some background point.
  - This is the standard fact about pseudo-Boolean functions. Write P as its unique multilinear (Möbius) polynomial in slit indicators. All third-order discrete derivatives vanish everywhere if and only if the degree is at most 2. That in turn holds if and only if the block-level I3 vanishes on all disjoint triples. (A block difference expands into a telescoping sum of single-slit differences with growing backgrounds, which is exactly the proof's `dif_insert` and `gen` induction.)
  - The "wild" content (the Born rule fails, so I3 ≠ 0) appears only as the assumption that some I3 is nonzero. The modelling axioms (nonneg, subnormalized) are not used in any essential way. The result holds for any real-valued set function with P(∅) = 0.
  - Since the proof also gives the converse, Result is a reformulation of Hypothesis: same content, different coordinates. Nothing new about nature follows from the wild claim.
- **NOVELTY:** Sorkin's hierarchy is already set up as grades of additivity of a measure on the event algebra. Saying "grade ≤ 2 if and only if all third-order differences vanish, and checking on atoms is enough" is the standard Möbius-inversion and k-additivity characterization. It is also used throughout the cooperative-game "interaction index" literature. I found no paper stating the exact lemma "singleton plus background is sufficient" for multi-slit tests. I count that as folklore rather than a new result, because it follows at once from the multilinear-degree characterization.
  - Searches: "pseudo-Boolean function degree ≤ k iff (k+1)-th discrete derivatives vanish" and "Sorkin quantum measure grade-2 third-order sum rule reduce to atoms".
  - Related: Henson's lemma (arXiv:1406.3281) on reducing the sum rule to partitions.
- **Small physics note:** The "Sinha et al. work exactly this way" claim is loose. Their experimental quantity uses D = ∅, plus the all-blocked term. That is the background-free case, which the authors themselves say is not sufficient in general.
- **Verdict:** Not worth keeping as a result about the hypothesis. It is a correct but known reformulation lemma.

Sources:
- [Sorkin, Quantum mechanics as quantum measure theory (gr-qc/9401003)](https://ar5iv.labs.arxiv.org/html/gr-qc/9401003)
- [Henson, Bounding quantum contextuality with lack of third-order interference (1406.3281)](https://arxiv.org/pdf/1406.3281)
- [Pseudo-Boolean function (Wikipedia)](https://wikipedia.com/wiki/Pseudo-Boolean_function)
- [Couceiro–Marichal–Waldhauser, Locally monotone Boolean and pseudo-Boolean functions (1107.1161)](https://arxiv.org/pdf/1107.1161)
- [Violation of no signaling in higher order quantum measure theories (1308.6065)](https://arxiv.org/pdf/1308.6065)
- [Density cubes and higher-order interference theories (1308.2822)](https://arxiv.org/pdf/1308.2822)
