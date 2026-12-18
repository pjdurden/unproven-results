# Near-ground-state quark matter must carry a finite amount of strangeness and lie a finite energy below every nucleus

- Hypothesis: #74 Strange matter is the true ground state ([file](../../hypotheses/074-strange-matter-is-the-true-ground-state.md), [Lean](../../formal/H074.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [074-near-ground-state-quark-matter-must-carry-a-finite-amount-of-try2.lean](074-near-ground-state-quark-matter-must-carry-a-finite-amount-of-try2.lean)

## Result

There is a fixed margin η > 0 (in units of strange quarks per baryon and of MeV per baryon) with two properties:

1. A ground state of neutral bulk quark matter exists.
2. Take any neutral composition whose energy per baryon is within η of every other neutral composition (an "η-approximate ground state"). Then:
   - its strangeness satisfies ys ≥ η;
   - its energy per baryon is at least η below every bound nucleus.

So matter that has only roughly reached equilibrium is still strange and still bound below iron, with uniform margins. Two-flavour matter can never be close to the ground state, not even approximately. Read for a lump of A baryons holding n strange quarks (so ys = n/A), the result says that getting anywhere near the ground state needs n ≥ ηA. The number of weak flavour changes required grows at least linearly with A. The result also implies the hypothesis back (`reverse`), so it is an equivalent form of Bodmer–Witten, stated as a robustness property.

## How it follows from the hypothesis

1. **Strangeness gap lemma (`strangeness_gap`).** Fix any level c below the iron energy. The set of neutral compositions with quark-matter energy ≤ c is closed, because it is cut out by continuous inequalities and equalities. It is also bounded: every coordinate lies in [0,3], since ye ≤ 2. So the set is compact.
   - If the set is empty, take δ = 1.
   - Otherwise the continuous function ys reaches its minimum on the set at some point q. If q had ys = 0, `ud_unstable` would put q above iron, which contradicts q having energy ≤ c < iron. So δ := ys(q) > 0.
   - In either case, every neutral composition with ys < δ has energy above c.
2. The hypothesis gives a neutral composition g that minimises energy, with E₀ := quarkE(g) below the iron energy. This g is an exact ground state, which proves part 1.
3. Apply step 1 with c = (E₀ + E_Fe)/2. This gives δ. Set η = min(δ, (E_Fe − E₀)/4) > 0.
4. Let p be an η-approximate ground state. Comparing p with g gives quarkE(p) ≤ E₀ + η < (E₀ + E_Fe)/2. If ys(p) < η ≤ δ, step 1 would force quarkE(p) > (E₀ + E_Fe)/2, a contradiction. So ys(p) ≥ η.
5. Also quarkE(p) + η ≤ E₀ + (E_Fe − E₀)/2 < E_Fe. Iron is the lowest nucleus (`fe_min`), so quarkE(p) + η is below the energy of every bound nucleus.
6. `reverse`: an exact ground state is also an η-approximate one. Applying the result to it at iron gives an energy-minimising neutral composition below ⁵⁶Fe, which is the hypothesis.

## Why the hypothesis is needed

Take the world where quark-matter energy is constant at 940 MeV and every nucleus has energy 930 MeV. All the World axioms hold there. Every neutral composition is an exact ground state, including the two-flavour composition (yu, yd, ys, ye) = (1, 2, 0, 0). That composition has ys = 0 < η for every η > 0, so the result fails. In general the strangeness bound and the energy margin both come from the ground state lying strictly below iron while two-flavour matter lies above it. Without that, the ground state can be non-strange or sit above the nuclei.

```lean
/-- `p = (yu, yd, ys, ye)` is an `η`-approximate ground state of neutral bulk quark matter:
it is neutral and its energy per baryon is within `η` of every neutral composition. -/
def NearGround (w : World) (η yu yd ys ye : ℝ) : Prop :=
  Neutral yu yd ys ye ∧
    ∀ a b c d, Neutral a b c d → w.quarkE yu yd ys ye ≤ w.quarkE a b c d + η

/-- A ground state exists, and there is a uniform margin `η > 0` such that every
`η`-approximate ground state has strangeness at least `η` per baryon and lies at least `η`
below every bound nucleus. -/
def Result (w : World) : Prop :=
  ∃ η : ℝ, 0 < η ∧
    (∃ yu yd ys ye, NearGround w 0 yu yd ys ye) ∧
    ∀ yu yd ys ye, NearGround w η yu yd ys ye →
      η ≤ ys ∧ ∀ Z A, w.bound Z A → w.quarkE yu yd ys ye + η < w.nucE Z A
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The two numbered properties do match `Result`: an exact ground state exists, and every η‑approximate ground state has ys ≥ η and sits η below every bound nucleus. The claimed `reverse` direction also holds: the exact ground state is also an η‑approximate one, which puts it below Fe and gives back `Hypothesis`. But the English goes further than the Lean in two places:
  - **A lump of A baryons.** It reads the result for a lump of A baryons, saying n ≥ ηA strange quarks and that the number of weak flavour changes grows at least linearly with A. The model is the bulk limit only (no finite A, no surface or Coulomb terms), and nothing in `World` counts weak transitions. That reading is interpretation, not the theorem.
  - **"Two‑flavour matter can never be close to the ground state."** This is right only within the η‑margin of this abstract model. It is not a physical statement about ud matter.
  Under the "if unsure, NO" rule, MATCH = NO.
- **From the wild part.** `Result` is logically equivalent to `Hypothesis`; the English itself says so ("an equivalent form of Bodmer–Witten"). The proof is a routine compactness argument: a continuous energy on a compact neutral simplex, plus `ud_unstable` (ys = 0 lies above Fe). So:
  - The **strangeness** conclusion comes from the modelling axiom `ud_unstable` together with continuity, not from the wild claim.
  - The **energy margin** is just the strict inequality in the hypothesis, written with a uniform slack.

  Nothing physical is added: it is the hypothesis restated in robust form, so FROM_WILD = NO.
- **Novelty.** It has been standard since Witten (1984) and Farhi–Jaffe (1984) that stable strange matter, if it exists, has finite strangeness (ys of order 1, with u, d and s in roughly equal amounts). It is also standard that two‑flavour matter must be unstable, since otherwise ordinary nuclei would decay strongly; that is the premise of the "stability window" analyses. Strangelet stability and the need for many weak conversions are also standard ideas (Farhi–Jaffe; strangelet literature). A web search on the Bodmer–Witten stability window and ud versus uds matter found only this standard framing. The "uniform η‑margin" wording adds nothing beyond compactness.
- **Verdict.** Not worth keeping. It is a mathematically trivial restatement of the hypothesis plus a modelling axiom, and it tells us nothing new about strange matter.

Sources:
- [arXiv:1210.1968](https://arxiv.org/pdf/1210.1968v1)
- [arXiv:1612.00755](https://web3.arxiv.org/pdf/1612.00755)
- [arXiv:hep-ph/0211070](https://arxiv.org/pdf/hep-ph/0211070)
- [arXiv:1104.3352](https://arxiv.org/pdf/1104.3352)
- [Strange matter (Wikipedia)](https://en.wikipedia.org/wiki/Strange_matter)
- [arXiv:1203.3820](https://arxiv.org/pdf/1203.3820)
