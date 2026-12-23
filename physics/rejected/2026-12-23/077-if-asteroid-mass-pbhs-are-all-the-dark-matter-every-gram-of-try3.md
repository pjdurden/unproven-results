# If asteroid-mass PBHs are all the dark matter, every gram of it evaporates between 1e25 s and 1e45 s

- Hypothesis: #77 All dark matter is asteroid-mass black holes ([file](../../hypotheses/077-all-dark-matter-is-asteroid-mass-black-holes.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [077-if-asteroid-mass-pbhs-are-all-the-dark-matter-every-gram-of-try3.lean](077-if-asteroid-mass-pbhs-are-all-the-dark-matter-every-gram-of-try3.lean)

## Result
Take the dark matter that exists today. All of it is in objects whose Hawking lifetime lies between 10^25 s and 10^45 s. Two things follow:

1. **None of it evaporates for a long time.** No part of the dark matter disappears within the next 10^25 s, about 2×10^7 times the present age of the universe.
2. **All of it eventually disappears.** Every gram has evaporated by 10^45 s.

So in this scenario dark matter is not a permanent part of the universe, and it has a definite expiry window. Stable-particle dark matter predicts nothing like this. The prediction also fails in other PBH scenarios:
- **Holes of about 1e15 g:** these survive to today but die much sooner than 10^25 s.
- **Stellar-mass or planetary-mass holes:** these outlive 10^45 s.

In Lean, the result says that the PBH mass density in holes with 10^25 ≤ lifetime ≤ 10^45 equals the full dark-matter density ρDM.

## How it follows from the hypothesis
1. **Lifetime grows with mass.** In the model the Hawking lifetime is (5120 π G²/ħc⁴)·M³. That is a positive constant times M³, so it increases with M for M ≥ 0 (`lifetime_mono`).
2. **Lower end of the window.** Using π ≥ 3, the lifetime of a 10^17 g hole is at least 10^25 s (`lt17`). The value is about 8.4×10^25 s.
3. **Upper end of the window.** Using π ≤ 4, the lifetime of a 10^23 g hole is at most 10^45 s (`lt23`). The value is about 8.4×10^43 s.
4. **The mass window sits inside the lifetime window.** Steps 1 to 3 together show that every mass in [10^17, 10^23] has a lifetime in [10^25, 10^45] (`hsub`).
5. **Squeeze.** The hypothesis puts mass ρDM in the window. By step 4 and monotonicity of the measure, the lifetime window holds at least ρDM. The world axiom pbh(univ) ≤ ρDM caps it at ρDM, so it holds exactly ρDM.

## Why the hypothesis is needed
Without the hypothesis the conclusion fails. In the world with no PBHs the lifetime window holds 0, not ρDM = 1, and that is the counterexample proved in `needs`.

Both halves of the claim matter:
- **"All the dark matter":** this is what makes the window hold the full ρDM. A population that is only a fraction of the dark matter falls short.
- **The 1e17 to 1e23 g range:** this is what puts every lifetime inside [10^25, 10^45]. A world where all the dark matter is in 10^15 g holes passes the survival axiom, since those holes live about 8×10^19 s, which is longer than the present age. But all of its dark matter is gone long before 10^25 s.

```lean
open MeasureTheory

/-- Masses whose Hawking lifetime lies between 1e25 s and 1e45 s. -/
def evaporationWindow : Set ℝ :=
  {M : ℝ | (10 : ℝ) ^ 25 ≤ lifetime M ∧ lifetime M ≤ (10 : ℝ) ^ 45}

/-- All of today's dark matter evaporates, none of it before 1e25 s and all of it
by 1e45 s. -/
def Result (w : World) : Prop :=
  w.pbh evaporationWindow = ENNReal.ofReal w.ρDM
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The Result says only one thing: the PBH measure of the set {M : 10^25 ≤ τ(M) ≤ 10^45} equals ρDM. The English goes further in three places:
  - **Clock zero.** It says no part of the dark matter "disappears within the *next* 10^25 s". But τ is the lifetime counted from formation, not from today. The two differ by about t_U ≈ 4×10^17 s. That is numerically negligible, but it is still a different statement.
  - **Comparisons the Result doesn't state.** "Stable-particle dark matter predicts nothing like this" and the claims about 10^15 g and stellar-mass holes are not part of the Result.
  - **Physics outside the model.** "All of it eventually disappears" assumes nothing else happens to the holes (no accretion, no mergers, no memory-burden slowdown). The World structure doesn't model any of that, but the English presents it as physics.
- **FROM_WILD.** The Result just converts the hypothesis's mass interval into a lifetime interval using the model's own formula τ ∝ M³, which increases with mass. The checks τ(10^17 g) ≈ 8×10^25 s and τ(10^23 g) ≈ 8×10^43 s are plain arithmetic. The squeeze step only uses the axiom pbh(univ) ≤ ρDM. So the hypothesis is just carried through a fixed monotone map, and the Result is a restatement of it. The wild physics, that PBHs actually are the dark matter, plays no role in the derivation. The pbh_survive axiom isn't used either.
- **NOVELTY.** The lifetime formula τ ∝ M³, the ~5×10^14 g evaporation threshold, and lifetimes of order 10^26 s for 10^17 g holes are all textbook results. The search found none that states the exact 10^17 g → 10^26 s figure, but 10^17 g is the standard lower edge of the asteroid-mass window, which is set by evaporation constraints. Treating "evaporates on a 10^25–10^45 s timescale" as a prediction of the asteroid-mass scenario is routine.
- **Search:** "primordial black hole 10^17 g Hawking lifetime 10^26 s asteroid-mass dark matter evaporation timescale".
  - Sources: [arXiv 2406.09483](https://arxiv.org/pdf/2406.09483), [arXiv 2503.21005](https://arxiv.org/pdf/2503.21005), [arXiv 2103.02815](https://arxiv.org/pdf/2103.02815), [arXiv 2012.12902 (BlackHawk)](https://arxiv.org/pdf/2012.12902), [arXiv 1908.05403](https://arxiv.org/pdf/1908.05403), [UNLV notes](https://www.physics.unlv.edu/%7Ejeffery/astro/black_hole/black_hole_primordial.html), [Slashdot / SciAm summary](https://tech.slashdot.org/story/24/09/30/0254210).
- **Verdict:** not worth keeping.
