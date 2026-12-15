# No constant coupling can bring a Lee-Wick pair's acausal pole more than halfway back to the real axis

- Hypothesis: #72 Effects precede causes at LHC scale ([file](../../hypotheses/072-effects-precede-causes-at-lhc-scale.md), [Lean](../../formal/H072.lean))
- Date: 2026-12-15
- Status: PROVED IN LEAN from the hypothesis (no extra axioms); Lean also proves a world where the result fails, so the modelling assumptions alone do not give it; not reviewed by a human
- Lean: [072-no-constant-coupling-can-bring-a-lee-wick-pair-s-acausal-pol.lean](072-no-constant-coupling-can-bring-a-lee-wick-pair-s-acausal-pol.lean)

## Result

Take an ordinary particle of mass `m` and its Lee-Wick partner of width `Γ`. The partner's pole sits at height `Γ/2` in the upper half energy plane, which is the acausal side. Let the pair rescatter through a constant contact coupling `g`. Summing the chain `D + D g D + D g D g D + ...` gives the dressed propagator `D / (1 - g D)`. The coupling may be any complex number: weak or strong, attractive or repulsive, absorbing or amplifying.

For every species there is a partner pole in the spectrum, heavier than the light particle, such that:

- **Acausality cannot be cured.** For every complex `g`, the dressed pair is singular at some energy with imaginary part at least `Γ/4`.
- **The bound is exact.** For some `g`, every singularity of the dressed pair has imaginary part exactly `Γ/4`.

So interactions can pull the acausal pole down to half its original height, but never further. One might expect a strongly absorbing interaction to damp the acausal mode away. It cannot, and the cancellation that makes the theory finite is the reason.

The statement concerns the light particle and its partner as a two-pole system. It does not cover couplings that depend on energy, or rescattering through any further poles of the same species.

## How it follows from the hypothesis

Write `M` for the partner's complex position, `r` for its residue, and `D(E) = 1/(E-m) + r/(E-M)`.

1. **Finiteness fixes the residue** (`tend_frac`, `residue_eq`). As `p²` grows, `p²` times the pair propagator tends to `1 + r`. The hypothesis says this limit is zero, so `r = -1`.
2. **Dressed form** (`chain_alg`, `dressed_eq`). Away from `m` and `M`, the dressed propagator is `N/Q`, with `N = (E-M) + r(E-m)` and `Q = (E-m)(E-M) - gN`.
3. **The coupling loses its grip on the centre** (`exists_root`). With `r = -1`, the energy drops out of `N`, leaving `N = m - M`. The coupling then changes only the constant term of the quadratic `Q`. The two roots are `(m+M)/2 + d` and `(m+M)/2 - d`, so their midpoint does not depend on `g`.
4. **One root stays high.** The midpoint has imaginary part `Im M / 2`. One of `d` and `-d` has nonnegative imaginary part, so one root is at least that high. The partner lies on the acausal side, so `Im M = Γ/2` and the bound is `Γ/4 > 0`.
5. **That root is a true singularity** (`pole_at`). `N = m - M` is nonzero because `M` is not real. Near the root, `Q` tends to zero while `N` stays fixed, so the dressed propagator is unbounded.
6. **The bound is reached** (`not_pole`, `sharp`). At `g = (M-m)/4`, `Q` is the perfect square `(E - (m+M)/2)²`. The two poles merge at height `Γ/4`, and the propagator is bounded near every other point.

## Why the hypothesis is needed

The counterexample in `needs` keeps almost all of the Lee-Wick picture. Its partner is heavier, unstable, has negative residue, and sits at the same acausal position `2 + i/2`. Only the residue changes, from `-1` to `-2`, so the ultraviolet cancellation fails.

In that world the coupling `g = 11/2 + 7i/2` moves both poles to `-1 - i/2` and `-3/2 - 5i/2`. Both lie in the causal half-plane, so the acausality is removed completely. An acausal, wrong-sign partner is therefore not enough: the exact cancellation is what locks the acausality in.

The acausal side matters as well. The midpoint argument only fixes the average height of the two poles at `Im M / 2`. This is positive, and so guarantees an acausal pole for every coupling, because the hypothesis places `M` in the upper half-plane.

```lean
/-- Energy-plane propagator of the light pole together with one partner pole `q`. -/
def pairEnergy (m : ℝ) (q : Pole) (E : ℂ) : ℂ :=
  1 / (E - (m : ℂ)) + (q.residue : ℂ) / (E - q.pos)

/-- The pair propagator after summing the rescattering chain `D + D g D + D g D g D + ...`
for a constant complex contact coupling `g`. -/
def dressedPair (m : ℝ) (q : Pole) (g : ℂ) (E : ℂ) : ℂ :=
  pairEnergy m q E / (1 - g * pairEnergy m q E)

/-- Every species has a heavier unstable partner pole at height `width / 2` above the real
axis such that, for every constant complex coupling, the dressed pair is still singular at
height at least `width / 4`; and for some coupling every singularity of the dressed pair
is at height exactly `width / 4`. -/
def Result (w : World) : Prop :=
  ∀ i : Fin w.n, ∃ q ∈ w.extraPoles i,
    w.lightMass i < q.mass ∧ 0 < q.width ∧ q.pos.im = q.width / 2 ∧
    (∀ g : ℂ, ∃ z : ℂ, q.width / 4 ≤ z.im ∧
      PoleAt (dressedPair (w.lightMass i) q g) z) ∧
    (∃ g : ℂ, ∀ z : ℂ, PoleAt (dressedPair (w.lightMass i) q g) z →
      z.im = q.width / 4)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: NOT FOUND

NOTES:

**MATCH.** The headline claims agree with `Result`.
- "For every complex `g`, singular at height at least Γ/4" is the first clause.
- "For some `g`, every singularity at exactly Γ/4" is the second clause. It is not vacuous, because the first clause guarantees a singularity for that `g` too.
- "Heavier", "unstable" and "pole at height Γ/2 on the acausal side" are all in `Result`.
- The English limits itself to the two-pole system and to constant couplings, as the Lean does.
- "Never further" must be read as "the higher of the two poles never goes below Γ/4". The other pole can go lower, even into the causal half-plane. The bullets say this correctly; the title is looser.
- The causal explanation and the r = -2 counterexample are not part of `Result`. They are presented as proof commentary and as the separate `needs` statement, so I do not count them as overclaiming.

**FROM_WILD.** Two wild ingredients do real work.
- **Finiteness:** it forces r = -1, which removes E from the numerator and fixes the sum of the two roots at m + M for every `g`. I checked the r = -2 counterexample by hand. At g = 11/2 + 7i/2 the roots sum to -5/2 - 3i and multiply to 1/4 + 13i/4, matching -1 - i/2 and -3/2 - 5i/2. Both are causal, so the bound fails without the cancellation.
- **Acausal position:** Im M = +Γ/2 makes the midpoint height +Γ/4. With M in the lower half-plane the midpoint is at -Γ/4, and at g = (M-m)/4 both poles are causal.
- **Not a restatement:** the hypothesis only covers the undressed pair (g = 0), while `Result` covers all `g`.

Reservations, none enough to change the answer:
- The acausal pole is assumed, not derived. The result shows that it persists.
- The negative-residue, `UVFinite` and `PoleAt` clauses are not needed. `PairUVFinite` alone gives r = -1.
- The mathematics is shallow: the sum of the roots of a quadratic.
- Arbitrary complex constant `g` in a near-pole energy propagator is a toy, not a unitary Lee-Wick field theory. The result should not be presented as a theorem about the Lee-Wick Standard Model.

**NOVELTY.** I found no statement of the Γ/4 bound, the coupling-independent midpoint, or "no constant coupling cures the acausality" for a Lee-Wick pair.

The mechanism is textbook control theory. With at least two more poles than zeros, the closed-loop pole sum does not depend on gain. MIT's root-locus Rule 7 states this for the real parts, which set stability there: https://web.mit.edu/people/klund/weblatex/node8.html. Here r = -1 is exactly the condition that gives two excess poles, so this is a new application of a known lemma. Cite that rule if the result is kept.

Searches covered:
- Lee-Wick resummed contact interaction and pole sums
- D/(1-gD) pole merging and exceptional points
- indefinite-metric trace conservation and bounds on the imaginary part
- ghost pole sum rules
- root-locus centroid invariance

Closest physics papers:
- https://arxiv.org/abs/0805.2156 (Lee-Wick O(N) model, emergent causality): abstract only; it mentions acausal properties but no such bound.
- https://arxiv.org/html/2501.04097v2 (ghost resonances, dressed propagator): about the first 60% read; none of the three claims is stated there.
- https://arxiv.org/abs/2611.10128 (complex-conjugate ghost poles): abstract only; no such claim.
- https://arxiv.org/pdf/1812.03603 (massive poles in Lee-Wick theory): search summary only; no such claim seen.

Because most of these were not read in full, NOT FOUND means not found in this search, not proven new.

**Verdict:** worth keeping as a small, correct toy-model result. Its value is the link from UV cancellation to a fixed pole midpoint to acausality that no constant coupling removes, not the algebra.
