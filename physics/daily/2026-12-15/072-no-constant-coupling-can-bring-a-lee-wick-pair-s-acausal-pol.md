# No constant coupling can bring a Lee-Wick pair's acausal pole more than halfway back to the real axis

- Hypothesis: #72 Effects precede causes at LHC scale ([file](../../hypotheses/072-effects-precede-causes-at-lhc-scale.md), [Lean](../../formal/H072.lean))
- Date: 2026-12-15
- Status: PROVED IN LEAN from the hypothesis (no extra axioms); Lean also proves a world where the result fails, so the modelling assumptions alone do not give it; not reviewed by a human; Lean rebuild passed at 9pm but the referee DISPUTES its meaning, origin or novelty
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

## 9pm verification (clean Lean rebuild + separate agent)
Clean rebuild, axiom gate and kernel replay passed.

Blind reading:
I'll read this by hand, covering the definitions, then what is proved, then what `Result` reduces to. I haven't compiled it, and I mark the reductions I derived myself.

## Bottom line

- The only results about `Hypothesis` are that some world satisfies it and some world doesn't.
- `Result` is only a definition. Nothing is proved about it, and no theorem links it to `Hypothesis`.
- Causality, retardation and time-domain behaviour appear only in comments.

## The data

**`Pole`**: three arbitrary reals (mass, width, residue) and a complex number `pos`, with no constraints.

**`World`**:
- It has a natural number `n ≥ 1` of species, so "for every species" is never vacuous.
- Each species has a real light mass `> 0`. Its residue `+1` and zero width are hard-coded in the formulas.
- Each species has a finite list of extra poles, which may be empty or contain duplicates. Duplicates count with multiplicity.
- Every listed pole has mass `> 0`, width `≥ 0`, `Re pos = mass` and `|Im pos| = width/2`. So `pos` determines mass and width.
- Residues are unrestricted: zero, positive or negative.
- These are all allowed:
  - width 0 (a real pole)
  - an extra pole exactly at the light mass
  - several poles at one position that cancel
- Conjugate poles are not required.

## The functions

**`propagator w i p2`** = `1/(p2+m²) + Σ r_q/(p2+M_q²)`, for every real `p2`, including negative values.
- Widths and `pos` do not appear.
- Where a denominator vanishes (`p2 = -m²` or `-M_q²`), that term is 0.

**`energyPropagator w i E`** = `1/(E-m) + Σ r_q/(E-pos_q)`.
- At a pole, the singular term is 0, so the function has a finite value there.
- The docstring calls this "the same propagator". It is a separate definition sharing only masses and residues, and no relation between the two is proved.

**`PoleAt f z₀`**: for all real `B` and all `ε > 0`, some `z` with `‖z-z₀‖ < ε` has `‖f z‖ > B`.
- This means unbounded near `z₀`. It does not mean a pole: essential or non-isolated singularities also qualify.
- `z = z₀` is allowed, but a single finite value cannot produce unboundedness, so the junk value there is harmless.
- For the rational functions used here, it does coincide with being a genuine, uncancelled pole.

**`PairUVFinite m q`**: `p2·(1/(p2+m²) + r/(p2+M²)) → 0` as `p2 → +∞`. The limit is always `1 + r`, so this says exactly **`r = -1`**.

**`UVFinite w i`**: the same for the full sum. It says exactly that **the extra residues sum to `-1`**, with multiplicity.

Neither finiteness condition depends on masses or widths, and neither involves a loop integral. Junk values don't matter because the limit is at `+∞`.

## `Hypothesis w`

For every species `i` there is at least one listed pole `q` such that all of these hold:
1. `m_i < M_q`
2. `r_q < 0`
3. `width_q > 0`
4. `Im pos_q > 0`
5. `energyPropagator w i` is unbounded near `pos_q`
6. `PairUVFinite m_i q`
7. `UVFinite w i`

Given the `World` constraints, this is equivalent to: **some listed `q` is heavier than the light pole, has residue exactly `-1` and lies strictly in the upper half-plane; the residues of all listed poles at `pos_q` do not sum to 0; and all extra residues sum to `-1`.**

- (2) is redundant given (6), and (3) is redundant given (4).
- (5) is not redundant, because a second pole at the same position with residue `+1` would cancel `q`.
- Apart from that one occurrence of `q`, the other extra residues must sum to 0. They are otherwise free: positive or negative, in either half-plane, or lighter than the light pole.
- `q` need not be unique.
- "Acausality" here means only an upper-half-plane singularity.

## What is proved

| Theorem | Content |
|---|---|
| `lw_prop`, `lw_pair` | In `lwWorld`, both the full and pair propagators equal `1/(p2+1) - 1/(p2+4)` for every real `p2`, including the junk points `-1` and `-4`. |
| `lw_energy` | The energy form equals `1/(E-1) - 1/(E-(2+i/2))` for every complex `E`, junk points included. |
| `lw_key` | For `p > 0` only, `p` times the propagator formula equals `3p/((p+1)(p+4))`. |
| `lw_tend` | That product tends to 0 at `+∞`. |
| `lw_pole` | The explicit energy function is unbounded near `2+i/2`. |
| `sat` | **Some** world satisfies `Hypothesis`. The witness has one species, light mass 1, and one extra pole with mass 2, width 1, residue `-1`. |
| `notAlways` | **Some** world fails it. The witness has one species and an empty pole list, so it fails simply because there is no `q`. |

`sat` and `notAlways` together show only that `Hypothesis` is neither contradictory nor automatic. They do not show that nature, or a typical model, satisfies it.

## `dressedPair` and `Result`

**`pairEnergy m q E`** = `P(E) = 1/(E-m) + r/(E-pos_q)`. All other extra poles are ignored.

**`dressedPair m q g E`** = `P/(1-gP)`.
- This is the closed form only. No series or convergence is stated.
- `g` is any complex constant, so unitarity or reality of the coupling is not imposed.
- Where `gP(E) = 1`, the value is 0, although the function is unbounded nearby.
- At `E = m` and `E = pos_q` it takes finite values built from the junk value of `P`.
- None of these isolated values affects `PoleAt`.
- At `g = 0` it is just `P`.

**`Result w`** says that for every species there is a listed `q` with `M_q > m_i`, `width_q = Γ > 0` and `Im pos_q = +Γ/2`, such that:
- **(A)** for every complex `g`, some singularity `z` of the dressed pair has `Im z ≥ Γ/4`. `z` may depend on `g`, and other singularities may be lower, even in the lower half-plane.
- **(B)** for at least one complex `g`, every singularity has `Im z = Γ/4` exactly. This is not vacuous, since (A) at that `g` supplies a singularity.

**`Result` does not mention** the sign of the residue, UV finiteness, or singularity of the full propagator. Its `q` is not tied to the `q` in `Hypothesis`.

### What `Result` reduces to (my derivation, not in the file)

Let `s = 2(M-m)/Γ > 0` and `ρ = √(1+s²) - s`, so `0 < ρ < 1`. For a pole meeting the mass, width and position conditions:
- (A) holds exactly when `-1 ≤ r < 0` or `0 < r ≤ ρ²`.
- (A) and (B) hold together exactly when **`r = -1` or `r = ρ²`**.

This has three consequences:

1. **`Hypothesis w → Result w` is true, though not stated or proved.** With `r = -1`, the dressed poles are the roots of a quadratic whose sum is `m + pos_q` for every `g`. Their imaginary parts therefore sum to `Γ/2`, so one is at least `Γ/4`. Choosing `g = (pos_q - m)/4` gives a double root at height exactly `Γ/4`.
2. **The converse is false.** Adding an unrelated pole of residue 5 to `lwWorld` breaks `UVFinite` but leaves `Result` true.
3. **`Result` does not force a wrong-sign partner.** The positive residue `r = ρ²` also works. For example, `m = 1`, `pos = 2.5 + 2i`, `Γ = 4`, `r = 1/4` gives `ρ = 1/2`, and `g = 2` puts a double pole at `3 + i`, whose height is `1 = Γ/4`.

`Result` is also not automatic: `plainWorld` fails it because its pole list is empty.

Referee:
MATCH: NO
FROM_WILD: YES
NOVELTY: NOT FOUND
NOTES:

**MATCH**
- The headline and the two bullets do match `Result`. For every constant complex `g`, some singularity has height at least Γ/4, and for some `g` all singularities sit at exactly Γ/4. The two-pole scope is also disclosed.
- The English then adds a causal claim that `Result` does not contain: "the cancellation that makes the theory finite is the reason", and later "the exact cancellation is what locks the acausality in". `Result` says nothing about finiteness or residues.
- That added claim is also false as stated. The lower bound holds for every residue -1 < r < 0, where the UV cancellation fails. My hand derivation (not Lean-checked):
  - Put ρ = |r|, Δ = M - m, γ = Im M = Γ/2. The zero of D is E0 = (M + rm)/(1 + r), with height γ/(1-ρ).
  - Write the dressed poles as E0 + u1 and E0 + u2. Then u1·u2 = ρΔ²/(1-ρ)², independent of `g`.
  - For both poles to lie below γ/2, both u's need imaginary part below -γ(1+ρ)/(2(1-ρ)).
  - The fixed product means they cannot both go below -√ρ·γ/(1-ρ). Since 2√ρ < 1+ρ, this is impossible.
- So a wrong-sign partner with no UV cancellation is equally incurable, and its bound is strict.
- The counterexample `r = -2` is arithmetically correct. It only shows that the bound can fail for that overly negative residue, not that exact cancellation is needed.
- What exact cancellation does give, among negative residues, is saturation: the minimum height Γ/4 is actually reached.
- **Fix:** delete the two causal sentences. Replace them with "finiteness fixes r = -1, which makes the midpoint independent of g and the bound exact". With that change I would answer YES.

**FROM_WILD**
- Two wild ingredients do real work. Finiteness forces r = -1, and the acausal placement forces Im M = +Γ/2.
- Put the same r = -1 pole in the lower half-plane and the midpoint drops to -Γ/4, so the result fails. Within negative residues, the full `Result` (bound plus saturation) holds only at r = -1.
- This is a narrow YES:
  - Once r = -1 is fixed, the rest is one line of algebra: the sum of the roots of a quadratic does not depend on its constant term.
  - Acausality is also put in by hand through Im M > 0. The result shows that it persists, not that it arises.
  - The `UVFinite` and full-propagator `PoleAt` clauses are not needed, because `PairUVFinite` and the pole position suffice.
  - `Result` does not by itself imply a wrong-sign partner. The blind reader's positive-residue example (r = 1/4) also satisfies it.

**NOVELTY**
- I ran four searches: Lee-Wick pole sum rules and coupling independence; the Lee-Wick O(N) model with resummed poles; root-locus centroid invariance under static feedback; and a lower bound or pole merger for any coupling. I read search results and summaries, not full papers.
- None stated the Γ/4 bound or its saturation. Closest material:
  - https://arxiv.org/abs/0704.1845 (source model)
  - https://arxiv.org/pdf/0805.2156 (Lee-Wick O(N) model; notes that width resummation changes the analytic structure)
  - https://arxiv.org/pdf/1812.03603 (pole structure of Lee-Wick propagators)
  - https://arxiv.org/html/2501.04097v2 (dressed ghost propagator and its pole locations)
  - https://arxiv.org/pdf/0908.2446 (acausal vertex displacements at the LHC)
  - https://arxiv.org/pdf/1605.02030 (microscopic acausality in a nonlocal theory)
- The underlying mathematics is not new. From my own knowledge, it is the standard root-locus fact that constant feedback leaves the sum of the poles unchanged when the relative degree is two or more. The control-theory search did not return a page stating this, so I have no citation. Only the Lee-Wick application appears unrecorded.

**Worth keeping?** Not as written. It is a correct and tidy toy lemma with real dependence on the hypothesis, but it is mathematically slight and its stated explanation is wrong. It is worth keeping only after the causal sentences are fixed. Its physical reach should also be stated modestly: a constant complex `g` in a near-pole, two-pole model is not the energy-dependent self-energy of an actual Lee-Wick theory.
