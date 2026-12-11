# A critical strangeness per baryon below which quark matter cannot reach iron

- Hypothesis: #74 Strange matter is the true ground state ([file](../../hypotheses/074-strange-matter-is-the-true-ground-state.md), [Lean](../../formal/H074.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [074-a-critical-strangeness-per-baryon-below-which-quark-matter-c-try3.lean](074-a-critical-strangeness-per-baryon-below-which-quark-matter-c-try3.lean)

## Result
If the Bodmer–Witten hypothesis holds, there is a sharp critical strangeness `s_c` with `0 < s_c < 2` strange quarks per baryon. It has three properties:

1. Every electrically neutral bulk quark matter with fewer than `s_c` strange quarks per baryon has energy per baryon strictly above ⁵⁶Fe.
2. There is a neutral composition with exactly `s_c` strange quarks per baryon whose energy per baryon equals that of ⁵⁶Fe.
3. Every neutral quark matter that lies strictly below iron has strictly more than `s_c` strange quarks per baryon. This includes the true ground state.

So the threshold that strangeness must cross to make matter more stable than iron is not reached by any matter below iron. It sits at a composition that is exactly degenerate with iron.

## How it follows from the hypothesis
1. **Lowering strangeness slightly (`below_shift`).** Take any neutral composition strictly below iron. It has `ys > 0`, because `ud_unstable` puts every `ys = 0` composition above iron. Mix it with a small amount `t` of the neutral two-flavour point `(1,2,0,0)`. The mixture is still neutral because the neutrality conditions are linear. Its strangeness is `(1-t)ys < ys`. By continuity of `quarkE` it stays below iron for small enough `t > 0`.
2. **Compactness (`lowSet_closed`, `lowSet_compact`).** The set of neutral compositions with energy at most iron is closed. All of its coordinates lie in `[0,3]`, so it fits inside a compact box and is therefore compact.
3. **The set is nonempty.** The hypothesis gives a neutral ground state strictly below iron, so the set from step 2 has at least one point.
4. **Defining `s_c`.** Strangeness `ys` is continuous, so it reaches a minimum on this compact nonempty set. Call the minimising point `m` and set `s_c = ys(m)`.
5. **`s_c > 0`.** If `s_c = 0`, then `ud_unstable` would put `m` strictly above iron, which contradicts `m` being in the set.
6. **Energy at `s_c` equals iron.** If `m` were strictly below iron, step 1 would produce a point of the set with lower strangeness, contradicting the minimality of `s_c`.
7. **Strict inequality below iron.** Any composition strictly below iron leads, by step 1, to a point of the set with smaller strangeness. That point's strangeness is at least `s_c`, so the original composition has strangeness strictly above `s_c`.
8. **`s_c < 2`.** Apply step 7 to the ground state, then use `ys ≤ 2`.
9. **Fewer than `s_c` means above iron.** A composition with `ys < s_c` cannot have energy at most iron, by the minimality of `s_c`.

## Why the hypothesis is needed
Consider the world of `notAlways`, where neutral quark matter has 940 MeV per baryon for every composition and iron has 930 MeV. No neutral composition has energy equal to iron's, so property 2 fails and `Result` is false there. The hypothesis supplies the one non-trivial ingredient: some strange matter at or below iron. Compactness and continuity then turn that single point into a sharp threshold.

```lean
/-- Critical strangeness: below `sc` strange quarks per baryon, all neutral quark matter is
above ⁵⁶Fe; at exactly `sc` some neutral matter is degenerate with ⁵⁶Fe; and every neutral
quark matter below ⁵⁶Fe carries strictly more than `sc` strange quarks per baryon. -/
def Result (w : World) : Prop :=
  ∃ sc : ℝ, 0 < sc ∧ sc < 2 ∧
    (∃ yu yd ye, Neutral yu yd sc ye ∧ w.quarkE yu yd sc ye = w.nucE 26 56) ∧
    (∀ yu yd ys ye, Neutral yu yd ys ye → ys < sc → w.nucE 26 56 < w.quarkE yu yd ys ye) ∧
    (∀ yu yd ys ye, Neutral yu yd ys ye → w.quarkE yu yd ys ye < w.nucE 26 56 → sc < ys)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches `Result` clause by clause: 0 < s_c < 2, everything below s_c is above ⁵⁶Fe, some composition at s_c is exactly degenerate with ⁵⁶Fe, and everything below iron has strangeness above s_c. "This includes the true ground state" isn't written into `Result`, but it follows directly from clause 3, so it isn't an overclaim. One wording quibble: the line "the threshold … is not reached by any matter below iron" just repeats clause 3.

- **Why FROM_WILD is NO.** `Result` is the extreme value theorem plus a sublevel-set argument. Take the set of neutral compositions with energy at or below iron. It is compact because it is closed and every coordinate lies in [0,3]. Strangeness reaches its minimum s_c on that set. The mixing step uses continuity to show that minimum sits exactly at the iron level.
  - The modelling axioms do the real work: continuity of `quarkE`, `ud_unstable` (which forces s_c > 0) and the linearity of `Neutral`.
  - The hypothesis is used only to make that set nonempty: it supplies one neutral point below iron. The things that make Bodmer–Witten wild are never used: that point being the global minimiser, the link to β-equilibrium, and metastability of nuclei. The minimiser clause is thrown away in the proof (`obtain ⟨…, hn, _, hlt⟩`).
  - Swap the hypothesis for "some neutral composition lies below some constant E, and all ys = 0 compositions lie above E" and the same theorem holds. That is a generic threshold-crossing lemma, not physics drawn from the wild idea.
  - `notAlways` shows only that nonemptiness is needed, which is trivial.

- **Physics.** s_c is an artefact of the model. It depends on how `quarkE` behaves at arbitrary out-of-equilibrium compositions, where bulk matter at zero pressure isn't even defined. It is not an observable. Different continuous extensions of the energy function give different values of s_c, and nothing predicts its value. In real models (MIT bag, NJL), stability windows are already stated in terms of B, m_s and α_s, or as ranges of strangeness fraction r_s.

- **Novelty.** I ran one web search. Bounds on the strangeness fraction needed for stability against ⁵⁶Fe are standard in the literature: the NJL analyses report stable quark matter for 0 < r_s < 0.48, extended to 0 < r_s < 0.79 in a later version. The Farhi–Jaffe stability window and the bag-constant criterion for stability against iron (B^{1/4} < 162.8 MeV) are equally standard. The abstract "existence of a minimum strangeness" is an immediate consequence of known results and of elementary topology. I did not find a paper stating it in exactly this compactness form.

- **Verdict.** Don't keep it. It's a correct but trivial topological corollary and doesn't test the wild hypothesis.

Sources:
- [arXiv hep-ph/0402234 (NJL analysis of dense quark matter, strange fraction bounds)](https://arxiv.org/pdf/hep-ph/0402234)
- [arXiv astro-ph/9809032 (Physics and Astrophysics of Strange Quark Matter)](https://arxiv.org/pdf/astro-ph/9809032)
- [arXiv nucl-th/0203007 (Charge and stability of SQM at finite T)](https://arxiv.org/pdf/nucl-th/0203007)
- [arXiv 1210.1968 (SQM stability vs ⁵⁶Fe, field correlator)](https://arxiv.org/pdf/1210.1968v1)
- [Strangelet – Wikipedia](https://en.wikipedia.org/wiki/Strangelet)
