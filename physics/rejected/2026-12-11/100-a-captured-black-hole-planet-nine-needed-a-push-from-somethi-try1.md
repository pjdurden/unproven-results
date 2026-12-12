# A captured black-hole Planet Nine needed a push from something other than the Sun

- Hypothesis: #100 Planet Nine is a primordial black hole ([file](../../hypotheses/100-planet-nine-is-a-primordial-black-hole.md), [Lean](../../formal/H100.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [100-a-captured-black-hole-planet-nine-needed-a-push-from-somethi-try1.lean](100-a-captured-black-hole-planet-nine-needed-a-push-from-somethi-try1.lean)

## Result

Suppose the hypothesis holds in some World. Then there is an unseen body with two properties:

1. Its radius is at most 40 G M_Earth / c². That is twice the Schwarzschild radius of 10 Earth masses, a few tens of centimetres.
2. At some time between the Sun's birth and now, the force on it per unit mass beyond the two-body pull of the Sun was not zero. This leftover force is the known field (planets, stars, Galaxy) plus the direct and indirect pulls of the other unseen bodies.

In words, Planet Nine could not have been captured by the Sun alone. Its capture required a third party.

## How it follows from the hypothesis

1. Take the body `j` given by the hypothesis. Keep three facts about it: it is a black hole (`radius ≤ 2Gm/c²`), it has a few Earth masses (`m ≤ 20 M_E`), and it was captured. Capture gives times `s < tc` in `[sunBirth, now]` where the two-body energy with `μ = G(M_sun + m)` is positive at `s` and negative at `tc`.
2. Size bound: multiply out with `le_div_iff₀`, then `radius·c² ≤ 2Gm ≤ 40 G M_E`.
3. Lemma `body_acc`: the acceleration Newton's law gives the body (`testAcc` over the other bodies, minus the reflex term `Gm·pull x`) equals `-(G(M_sun+m))·pull x + perturb w j t`.
4. Suppose the leftover force (`perturb`) were zero on all of `[sunBirth, now]`. By step 3, the body would then move in a pure Kepler field with `μ = G(M_sun+m)` on `[s, tc]`.
5. The body never sits at the Sun. `BodiesObey` keeps it out of `occupied t`, which contains `0`. So `‖x‖ ≠ 0` there.
6. Lemma `energy_deriv`: in a Kepler field with `x ≠ 0`, `‖v‖²/2 - μ/‖x‖` has derivative zero. The proof writes `‖x‖ = √(‖x‖²)` and uses the chain rule for `norm_sq`, `sqrt` and `inv`. The terms `⟪v, -μx/‖x‖³⟫` and `μ⟪x,v⟫/‖x‖³` cancel.
7. Lemma `energy_const`: by the mean value theorem, the energy at `tc` equals the energy at `s`.
8. A positive number cannot equal a negative one, so the assumption in step 4 fails. That gives the time required in part 2 of the Result.

## Why the hypothesis is needed

The Result asks for an unseen body that is compact and that felt a non-solar force. The World `eW` has no unseen bodies at all, so the Result fails there (`needs`). More generally, the Result fails in any World where every unseen body feels only the Sun. What forces the Result is the claimed capture together with Newtonian motion. Energy cannot change sign in a pure two-body orbit, so capture means a third body must have acted. The black-hole and mass clauses add the bound that this body is ball-sized.

```lean
/-- Force per unit mass on unseen body `j` beyond the two-body pull of the Sun:
the known field plus the other unseen bodies (direct and indirect terms). -/
def perturb (w : World) (j : Fin w.S.k) (t : ℝ) : E3 :=
  w.S.known t (w.actual.bpos j t) +
    ∑ i ∈ Finset.univ.erase j, (w.S.G * w.S.mass i) •
      (pull (w.actual.bpos i t - w.actual.bpos j t) - pull (w.actual.bpos i t))

/-- Some unseen body no larger than `40 G M_E / c^2` felt a non-solar force at some time
since the birth of the Sun. -/
def Result (w : World) : Prop :=
  ∃ j : Fin w.S.k, w.S.radius j ≤ 40 * w.S.G * w.S.earthMass / w.S.c ^ 2 ∧
    ∃ t ∈ Set.Icc w.S.sunBirth w.S.now, perturb w j t ≠ 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English matches `Result`. Part 1, radius ≤ 40 G M_E/c², is exactly the bound in `Result`. Part 2, a nonzero `perturb` at some time in [sunBirth, now], is the same as `perturb w j t ≠ 0` for some t in that interval. Two small problems. First, "a few tens of centimetres" overstates the size: 40 G M_E/c² is about 18 cm. Second, the line "could not have been captured by the Sun alone" is a gloss on the result, not part of it. Neither changes what is claimed.
- **FROM_WILD:** The proof relies on one thing: in a pure Kepler field, two-body energy is conserved. So the energy cannot go from positive at time s to negative at time tc. This is textbook mechanics. A two-body system cannot capture anything unless a third body or dissipation removes energy. It applies to any captured body: a free-floating planet, a rock, anything.
  - The wild part is "primordial black hole". The `IsPrimordial` clause is never used. The `IsBlackHole` and `FewEarthMasses` clauses only multiply out to give the radius bound. That bound is attached to the conclusion and is not needed to get the nonzero force.
  - `Shapes` and uniqueness are also not used.
  - So the result comes from the modelling assumptions (Newtonian motion plus the definition of `Captured`) and plain arithmetic, not from the black-hole idea. The "ball-sized" part just restates the hypothesis.
- **NOVELTY:** Capture needing a third body is standard. Scholtz & Unwin themselves treat capture of a PBH as comparable to capture of a free-floating planet, which involves interactions with a star or cluster. My one web search did not find a source that states this exact formal statement. I'm still marking it KNOWN because it is basic celestial mechanics, not because I found a paper that says it.
- **Verdict:** Not worth keeping. It is energy conservation in the two-body problem with a decorative size bound attached.
- **Sources:**
  - [arXiv 1909.11090](https://arxiv.org/abs/1909.11090v1)
  - [PRL 125, 051103](https://doi.org/10.1103/physrevlett.125.051103)
  - [ADS](https://ui.adsabs.harvard.edu/abs/2020PhRvL.125e1103S)
  - [APS Physics synopsis](https://physics.aps.org/articles/v13/s97)
  - [Discover](https://www.discovermagazine.com/planet-nine-might-be-a-black-hole-the-size-of-a-baseball-40160)
