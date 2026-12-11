# A finite strangeness gap: no neutral quark matter with a trace of strangeness is as low as iron, yet some strange matter is below it

- Hypothesis: #74 Strange matter is the true ground state ([file](../../hypotheses/074-strange-matter-is-the-true-ground-state.md), [Lean](../../formal/H074.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [074-a-finite-strangeness-gap-no-neutral-quark-matter-with-a-trac-try1.lean](074-a-finite-strangeness-gap-no-neutral-quark-matter-with-a-trac-try1.lean)

## Result
In any World where the hypothesis holds, there is a fixed number ε > 0 with two properties:
1. Some neutral bulk quark-matter composition lies strictly below ⁵⁶Fe in energy per baryon.
2. Every neutral composition with energy per baryon at or below ⁵⁶Fe has at least ε strange quarks per baryon.

So the region of compositions that can compete with iron is cut off from the two-flavour (u,d) region by a gap of finite width. Adding only a small amount of strangeness never reaches it. If a nucleus with A baryons is to end up in bulk matter that competes with iron, it must gain at least εA strange quarks. Every one of those comes from a weak flavour change, so the number of weak conversions needed grows with A. It is not a single small step. The converse also holds, so given the World axioms, Result is equivalent to the hypothesis.

## How it follows from the hypothesis
1. Pack the composition into a point p ∈ ℝ⁴. Let `lowSet f t` be the set of neutral points with f(p) ≤ t. It is an intersection of seven sets, each closed because it is cut out by a non-strict inequality or an equality of continuous functions.
2. Neutrality forces 0 ≤ yu, yd, ys ≤ 3 and 3·ye = 6 − 3yd − 3ys ≤ 6. So `lowSet` sits inside the compact box [0,3]⁴, and being closed, it is compact.
3. Take f = quarkE (continuous) and t = E(⁵⁶Fe). The hypothesis gives a neutral composition strictly below iron, so this compact set is nonempty.
4. The coordinate ys is continuous, so it reaches a minimum d on the set at some composition (a, b, d, e).
5. If d were 0, that point would be neutral two-flavour matter with energy at or below iron. This contradicts `ud_unstable`. So d > 0. Set ε = d.
6. Any neutral composition at or below iron is in the set, so its ys is at least the minimum ε.
7. (Converse) Suppose Result holds. Minimise quarkE over the same nonempty compact set. The minimiser is at or below the composition that is below iron, so it is itself below iron. Any composition outside the set is above iron, so the minimiser is a global minimiser. This is exactly the hypothesis.

## Why the hypothesis is needed
Steps 1, 2, 4, 5 and 6 only need the background axioms. They show that a gap would separate any matter that competes with iron from the u,d region. But without the hypothesis that region can be empty, and then Result's existence claim fails. In the `notAlways` World, quarkE is 940 MeV everywhere and iron is 930 MeV, so nothing is below iron and Result is false. `needs` proves this by applying `reverse` to that World.

```lean
/-- Strangeness gap: some neutral bulk quark matter lies below ⁵⁶Fe, and every neutral
composition at or below ⁵⁶Fe carries at least `ε > 0` strange quarks per baryon. -/
def Result (w : World) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧
    (∃ yu yd ys ye, Neutral yu yd ys ye ∧ w.quarkE yu yd ys ye < w.nucE 26 56) ∧
    ∀ yu yd ys ye, Neutral yu yd ys ye → w.quarkE yu yd ys ye ≤ w.nucE 26 56 → ε ≤ ys
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The title and points 1–2 of the English do match `Result`. The rest goes beyond it:
  - "the number of weak conversions needed grows with A" and "it is not a single small step" are physics readings of the theorem. `Result` says nothing about nuclei turning into quark matter, about A, or about weak processes.
  - The text says the converse holds, so `Result` is equivalent to the hypothesis. That depends on `reverse` and `needs`, which are cited but not shown. They are extra claims beyond the `Result` statement.
  - Since I was told to answer NO when unsure, the answer is NO.
- **FROM_WILD:** The English itself says that, under the World axioms, `Result` is equivalent to `Hypothesis`. So it restates the hypothesis.
  - The existence part of `Result` is just the hypothesis's "below ⁵⁶Fe" clause, with nothing added.
  - The gap part (ε > 0) uses no part of the wild assumption. It follows from standard maths: the set of neutral compositions is compact, `quarkE` is assumed continuous, and `ud_unstable` (an axiom) rules out ys = 0. Steps 1, 2, 4, 5 and 6 of their own argument use only the background axioms.
  - The hypothesis is used only to make the set non-empty, which is a minor role. ε is also never given a value, so the gap could be tiny. The "grows with A" story adds nothing beyond "a finite fraction of baryons must change flavour".
  - The continuity of `quarkE` is a modelling assumption doing the real work. It also ignores the finite-size effects (surface and curvature terms) that actually control how stable strangelets are.
- **NOVELTY:** Witten (1984) and Farhi & Jaffe (PRD 30, 2379, 1984) already explain why nuclei could be metastable even if strange matter were the true ground state. Turning a nucleus into strange matter would take of order A strangeness-changing weak transitions. Two-flavour matter is unstable, so a small amount of strangeness does not help. Later literature says the same: decay of a nucleus into strange quark matter needs very high-order weak processes and has a lifetime longer than the age of the universe (Buballa & Oertel 1998; reviews). The compactness argument just repackages this textbook point.
- **Verdict:** Not worth keeping. It is a restatement of the hypothesis plus a trivial compactness result, and its physics content is well known.

Sources:
- [Fermilab Pub-88-058-A](https://lss.fnal.gov/archive/1988/pub/Pub-88-058-A.pdf)
- [arXiv hep-ph/9810529 (Buballa & Oertel)](https://arxiv.org/pdf/hep-ph/9810529v1)
- [Strangelet – Wikipedia](https://en.wikipedia.org/wiki/Strangelet)
- [Strangeness in nuclear physics, arXiv:1605.00557](https://arxiv.org/pdf/1605.00557)
- [Strangelets – finite size, arXiv:1904.04534](https://arxiv.org/pdf/1904.04534)
- [Nature 317, 407](https://dx.doi.org/10.1038/317407a0)
