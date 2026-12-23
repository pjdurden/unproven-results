# Unproven results

Every day an AI pipeline takes hypotheses from two lists of 100 open problems
([math](math/hypotheses.md), [physics](physics/hypotheses.md)) and tries to prove new
results **conditional** on one of them: Lean 4 theorems of the form

```lean
theorem main : Hypothesis → Result
```

Nothing here proves any hypothesis. A result says only "if this hypothesis is true, then
this follows."

| Path | What it is |
|---|---|
| `<field>/hypotheses/` | the 100 hypotheses, one file each (also one GitHub issue each) |
| `<field>/formal/H<nnn>.lean` | the frozen Lean statement of a hypothesis |
| `<field>/daily/<date>/` | that day's results: write-up (`.md`) and Lean proof (`.lean`) |
| `<field>/verification/<date>.md` | the 9pm clean rebuild plus a separate re-read: VALID, DISPUTED or INVALID |
| `<field>/rejected/` | attempts the referee turned down |

Results dated 2026-11-24 are prose only, from before Lean was required. A result is
announced only when it has a Lean proof and the 9pm verification marks it VALID. No human
has reviewed these.

<!-- unproven-papers:start -->
## Papers

Each one proves that a result follows if a named open problem is true. The main implication is checked in Lean 4; the open problem itself is not proved. Produced by an automated AI pipeline, not peer reviewed.

- A Dense Rational-Distance Set Implies Locally Dense Rational-Distance Sets with Arbitrarily Small p-adic Distances. *Assumes: A dense rational-distance set exists.* [DOI 10.5281/zenodo.25553387](https://doi.org/10.5281/zenodo.25553387) · [Lean proof](https://github.com/pjdurden/unproven-results/blob/main/math/daily/2026-11-25/019-from-a-dense-rational-distance-set-to-rational-distance-sets.lean)
- A Topological Form of Palis's Finitude Conjecture Implies That Densely Many Systems Have Finitely Many Terminal Energies. *Assumes: Palis global finitude conjecture.* [DOI 10.5281/zenodo.25552969](https://doi.org/10.5281/zenodo.25552969) · [Lean proof](https://github.com/pjdurden/unproven-results/blob/main/math/daily/2026-11-25/100-densely-many-systems-have-one-finite-colouring-that-determin.lean)
- A One-Electron Universe Has at Most Two Asymptotic Particle Legs, and Two Legs Force a Finite History of Fixed Parity. *Assumes: One-electron universe.* [DOI 10.5281/zenodo.25552424](https://doi.org/10.5281/zenodo.25552424) · [Lean proof](https://github.com/pjdurden/unproven-results/blob/main/physics/daily/2026-11-25/030-a-one-electron-universe-has-at-most-two-asymptotic-particle.lean)
- Odd Coverings Give an 𝔽₂[X] Polynomial Whose Shifts All Have an Odd Cyclotomic Factor. *Assumes: An odd covering system exists.* [DOI 10.5281/zenodo.25513810](https://doi.org/10.5281/zenodo.25513810) · [Lean proof](https://github.com/pjdurden/unproven-results/blob/main/math/daily/2026-11-26/025-odd-coverings-give-an-x-polynomial-whose-shifts-all-have-an.lean)
- If the Andrews–Curtis Conjecture Fails, Some Counterexample Admits No Partial Elimination of Generators. *Assumes: Andrews-Curtis conjecture fails.* [DOI 10.5281/zenodo.25542671](https://doi.org/10.5281/zenodo.25542671) · [Lean proof](https://github.com/pjdurden/unproven-results/blob/main/math/daily/2026-12-15/034-a-presentation-of-the-trivial-group-in-which-andrews-curtis.lean)
- Fuglede's conjecture in dimensions 1 and 2 implies infinite packings by translates. *Assumes: Fuglede conjecture in dimensions 1 and 2.* [DOI 10.5281/zenodo.25513384](https://doi.org/10.5281/zenodo.25513384) · [Lean proof](https://github.com/pjdurden/unproven-results/blob/main/math/daily/2026-11-28/056-spectral-sets-in-the-line-and-the-plane-admit-infinite-packi.lean)
- Dvali's Species Hypothesis Forces Near-Degenerate Mass Twins for 99 Percent of Species. *Assumes: 10^32 particle species weaken gravity.* [DOI 10.5281/zenodo.25471718](https://doi.org/10.5281/zenodo.25471718) · [Lean proof](https://github.com/pjdurden/unproven-results/blob/main/physics/daily/2026-12-15/071-with-10-32-species-at-least-99-percent-have-a-near-twin-in-m.lean)
- A One-Dimensional Real Closed-Universe Hilbert Space Freezes Every Divisible-Time Evolution of Prepared States. *Assumes: A closed universe has only one quantum state.* [DOI 10.5281/zenodo.25472119](https://doi.org/10.5281/zenodo.25472119) · [Lean proof](https://github.com/pjdurden/unproven-results/blob/main/physics/daily/2026-12-15/022-no-clock-in-a-closed-universe-every-divisible-time-evolution.lean)
- If Metallic Hydrogen Is a Superconducting Superfluid, a Flux-Tuned Rotating Ring Has an Exact, Universal Rotation Period. *Assumes: Metallic hydrogen is a superconducting superfluid.* [DOI 10.5281/zenodo.25439590](https://doi.org/10.5281/zenodo.25439590) · [Lean proof](https://github.com/pjdurden/unproven-results/blob/main/physics/daily/2026-12-15/091-in-some-megabar-metallic-liquid-state-a-rotating-hydrogen-ri.lean)
- Short-Distance Dimensional Reduction Implies Finite Massless One-Loop Proper-Time Integrals in a Window of Critical Dimensions and a Spectral-Dimension Sum Rule. *Assumes: Spacetime becomes two-dimensional at short distance.* [DOI 10.5281/zenodo.25439357](https://doi.org/10.5281/zenodo.25439357) · [Lean proof](https://github.com/pjdurden/unproven-results/blob/main/physics/daily/2026-12-16/016-if-spacetime-is-two-dimensional-at-short-distance-every-mass.lean)
- Under MOND, a Galaxy with the Baryons of N Equal Galaxies Shows About 1/√N of Their Combined Apparent Dark Matter. *Assumes: Gravity changes at low acceleration.* [DOI 10.5281/zenodo.25438888](https://doi.org/10.5281/zenodo.25438888) · [Lean proof](https://github.com/pjdurden/unproven-results/blob/main/physics/daily/2026-12-16/078-far-out-a-galaxy-with-the-baryons-of-n-equal-galaxies-shows.lean)
- The Degree-57 Moore Graph and Ramsey Numbers of the Four-Cycle Versus Large Stars. *Assumes: The degree-57 Moore graph exists.* [DOI 10.5281/zenodo.25430097](https://doi.org/10.5281/zenodo.25430097) · [Lean proof](https://github.com/pjdurden/unproven-results/blob/main/math/daily/2026-12-16/064-the-ramsey-number-r-c4-k-1-3193-equals-3251-and-r-c4-k-1-n-i.lean)
- Frankl's Conjecture Implies a Constant Bound on Average First-Hit Cost in Union-Closed Families. *Assumes: Union-closed sets conjecture.* [DOI 10.5281/zenodo.25428374](https://doi.org/10.5281/zenodo.25428374) · [Lean proof](https://github.com/pjdurden/unproven-results/blob/main/math/daily/2026-11-25/058-in-a-union-closed-family-a-fixed-list-of-questions-finds-an.lean)

<!-- unproven-papers:end -->
## Add a problem

Anyone can suggest an open math or physics problem for the pipeline to work from.
[Open a "Propose a problem" issue](https://github.com/pjdurden/unproven-results/issues/new?template=propose-problem.yml)
with the claim, why it is open, and a source. Accepted proposals are added to
`math/hypotheses.md` or `physics/hypotheses.md` as the next number (101, 102, …). From the
next daily run on, the pipeline tries to prove results conditional on them, and each one
gets its own tracking issue, like the first 100.
