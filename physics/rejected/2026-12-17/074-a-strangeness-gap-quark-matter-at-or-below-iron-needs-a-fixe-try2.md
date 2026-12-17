# A strangeness gap: quark matter at or below iron needs a fixed minimum strange fraction

- Hypothesis: #74 Strange matter is the true ground state ([file](../../hypotheses/074-strange-matter-is-the-true-ground-state.md), [Lean](../../formal/H074.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [074-a-strangeness-gap-quark-matter-at-or-below-iron-needs-a-fixe-try2.lean](074-a-strangeness-gap-quark-matter-at-or-below-iron-needs-a-fixe-try2.lean)

## Result

There is one number δ > 0, the same for every nucleus, with two properties:

1. Some electrically neutral bulk quark matter has lower energy per baryon than every existing nucleus.
2. Every neutral bulk quark composition whose energy per baryon is at or below that of ⁵⁶Fe has at least δ strange quarks per baryon.

So matter below iron cannot be reached by adding a small amount of strangeness. It is separated from strangeness-free matter by a finite gap in the strange fraction. In a lump of A baryons, any composition at or below iron has at least δA strange quarks, so at least δA strangeness-changing weak conversions are needed to get there. That number grows in proportion to A. The theorem `reverse` shows the Result also implies the Hypothesis, so the two are equivalent within the model.

## How it follows from the hypothesis

1. Define `stableSet w E` as the set of points `(yu, yd, ys, ye)` in ℝ⁴ that are neutral and have `quarkE ≤ E`. The lemma `mem_stableSet` unpacks membership into `Neutral` plus the energy bound.
2. `stableSet_compact`: for every cutoff E this set is compact. It is closed because it is built from finitely many non-strict inequalities and equations in continuous functions, including `quarkE`, using `quarkE_cont`. It is bounded because neutrality forces 0 ≤ yu, yd, ys ≤ 3 and 3·ye = 2yu − yd − ys ≤ 6. So it sits inside a compact box.
3. Take E = energy per baryon of ⁵⁶Fe. The Hypothesis gives a neutral composition strictly below iron, so `stableSet w E` is not empty.
4. The strange fraction p ↦ ys is continuous. On a nonempty compact set it reaches its minimum at some composition q = (a, b, c, d). Set δ = c.
5. δ > 0. If c = 0, then q is neutral two-flavour matter at or below iron. That contradicts `ud_unstable`.
6. Property 2 is minimality: any neutral composition at or below iron lies in the set, so its ys ≥ c = δ.
7. Property 1 comes from the Hypothesis's composition. Its energy is below iron, and iron is at or below every nucleus (`fe_min`).
8. `reverse`: given the Result, take the set with cutoff E equal to the energy of the composition that lies below every nucleus. Minimise `quarkE` over this compact set. Every neutral composition outside the set has a higher energy than E, so the minimiser is a global minimum over all neutral matter, and it lies below ⁵⁶Fe. That is the Hypothesis.

## Why the hypothesis is needed

Without the Hypothesis, the set of neutral quark matter at or below iron can be empty. Then nothing sits below the nuclei, and the gap has nothing to apply to. In the world `flatWorld`, every quark composition has 940 MeV per baryon and every nucleus has 930 MeV. Part 1 of the Result fails there, because it would need 940 < 930. The background axioms only rule out two-flavour matter below iron. The Hypothesis supplies the strange matter below iron. Compactness then turns "some strange matter below iron" into "all matter below iron has at least a fixed amount of strangeness" with a δ that holds uniformly. Step 8 shows the Result carries the full content of the Hypothesis.

```lean
/-- Strangeness gap: some neutral bulk quark matter lies below every nucleus, and there is a
fixed `δ > 0` such that every neutral composition at or below ⁵⁶Fe has at least `δ` strange
quarks per baryon. -/
def Result (w : World) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    (∃ yu yd ys ye, Neutral yu yd ys ye ∧ ∀ Z A, w.bound Z A → w.quarkE yu yd ys ye < w.nucE Z A) ∧
    ∀ yu yd ys ye, Neutral yu yd ys ye → w.quarkE yu yd ys ye ≤ w.nucE 26 56 → δ ≤ ys
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** Both properties in the English summary are what `Result` says. The English then claims more than `Result` does:
  - It says "at least δA strangeness-changing weak conversions are needed." That is a physical reading added on top. `Result` says nothing about weak rates or lumps of A baryons.
  - It says "the two are equivalent within the model." That relies on a separate theorem, `reverse`, which is not part of `Result` and was not shown to us.
  
  Since I was told to answer NO when unsure, the answer is NO.

- **FROM_WILD.** `Result` does not depend on the wild part of the hypothesis.
  - Part 2 (the strangeness gap) holds in every `World`, with or without the Hypothesis. The set of neutral compositions at or below ⁵⁶Fe is compact, because the neutral set is a bounded polytope and `quarkE_cont` makes the energy cut closed. `ud_unstable` means `ys > 0` everywhere on that set. If the set is empty, any δ works. If not, the minimum of `ys` on it is positive. So the gap comes entirely from the modelling assumptions plus compactness.
  - Part 1 is just the Hypothesis made weaker: some neutral composition below iron, then `fe_min`. The Hypothesis's global-minimum clause is dropped.
  - `reverse` is ordinary minimisation over a compact set, so the "equivalence" adds nothing.
  
  Overall, `Result` is a weakened restatement of the Hypothesis joined to a gap that holds for free.

- **NOVELTY.** The physics is textbook. Ordinary nuclei are protected from turning into strange matter because the conversion needs a finite strangeness fraction, which means about A simultaneous weak interactions. That suppresses it for large A (Witten 1984, Farhi–Jaffe 1984). Lighter nuclei are protected because they sit below strangelets of the same A. The finite-strangeness-gap idea is also routine: two-flavour matter is unbound, and stable strange quark matter has `ys` around 1.
  - Search: "nuclei stable against conversion to strange matter requires many simultaneous weak interactions proportional to A Farhi Jaffe".
  - Sources: [Internal Constitution of Neutron and Strange Stars (astro-ph/9706236)](https://arxiv.org/pdf/astro-ph/9706236), [NJL-model analysis of dense quark matter (hep-ph/0402234)](https://arxiv.org/pdf/hep-ph/0402234), [Fermilab Pub-88-058-A](https://lss.fnal.gov/archive/1988/pub/Pub-88-058-A.pdf), [Strangelet (Wikipedia)](https://en.wikipedia.org/wiki/Strangelet), [Comment on combustion of a neutron star into a quark star (1411.2407)](https://arxiv.org/pdf/1411.2407).

- **Verdict:** reject. It is not worth keeping.
