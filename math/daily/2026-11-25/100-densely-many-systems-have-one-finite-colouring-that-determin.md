# Densely many systems have one finite colouring that determines the terminal value of every continuous energy

- Hypothesis: #100 Palis global finitude conjecture ([file](../../hypotheses/100-palis-global-finitude-conjecture.md), [Lean](../../formal/H100.lean))
- Date: 2026-11-25
- Status: PROVED IN LEAN from the hypothesis (no extra axioms); proof attempts without the hypothesis failed (evidence, not proof); not reviewed by a human; rebuilt and re-read at 9pm
- Lean: [100-densely-many-systems-have-one-finite-colouring-that-determin.lean](100-densely-many-systems-have-one-finite-colouring-that-determin.lean)
- Paper (preprint): [100-densely-many-systems-have-one-finite-colouring-that-determin.pdf](100-densely-many-systems-have-one-finite-colouring-that-determin.pdf) ([LaTeX source](100-densely-many-systems-have-one-finite-colouring-that-determin.tex)), DOI [10.5281/zenodo.25552969](https://doi.org/10.5281/zenodo.25552969)

## Result

Let f be a self-map of a closed manifold M. Call a continuous function V : M → ℝ an energy for f if V(f(x)) ≤ V(x) for all x. Conserved quantities and Lyapunov functions are examples.

Say that f has **finitely many terminal energies** if there are

- a number N,
- a colouring c of M with N available colours, and
- a Lebesgue-null set E,

all chosen before any energy, such that for every energy V there are N real numbers v(1), ..., v(N) with

V(f^m(x)) → v(c(x)) for every x outside E.

Result: on every closed manifold and for every r ≥ 1, including r = ∞, the systems with finitely many terminal energies are C^r dense among diffeomorphisms and C^r dense among self-maps.

Thus the same N bounds the number of terminal values of all energies at once, up to a null set of initial points. The colour of the initial point determines the terminal value of every energy simultaneously. Energies are only assumed continuous, and they need not be strict anywhere.

## How it follows from the hypothesis

1. Along every orbit an energy is nonincreasing (`energy_antitone`).
2. If f(A) = A, every point of A has a T-th preimage inside A (`iterate_preimage`).
3. An energy V is constant on every attractor A (`energy_const`). Let x ∈ A have a forward orbit whose closure contains A.
   - For each T, V(f^T(z)) ≤ V(f^T(x)) holds for z on the orbit of x, hence for all z in A by continuity.
   - Choose b ∈ A with f^T(b) = x. Then V(x) ≤ V(f^T(x)), so V equals V(x) on the whole orbit of x.
   - By continuity V = V(x) on A.
4. If the omega-limit set of x lies in A, then V(f^m(x)) converges to the constant value of V on A (`energy_tendsto`). The sequence is monotone and bounded by compactness, so it converges. The orbit has a cluster point y by compactness. The limit equals V(y), and y ∈ A.
5. Let f have finitely many attractors whose basins cover almost all of M. Colour a point by one attractor whose basin contains it, with one spare colour for the uncovered null set E. Neither the colouring nor E depends on V. Steps 3 and 4 give the terminal values (`finite_energy`).
6. The hypothesis says such f are dense among diffeomorphisms and among self-maps. The larger set of systems with finitely many terminal energies is therefore dense too (`main`).

## Why the hypothesis is needed

Steps 1 to 5 concern a single system that already has finitely many attractors with basins covering almost everything. They do not produce such a system near a given one. That comes only from the hypothesis.

The conclusion is not automatic for an individual system. For the identity map of a circle every continuous function is an energy and is its own terminal value, so no finite colouring works. Systems with infinitely many attracting periodic orbits are another obstruction. Their basins are disjoint open sets, and an energy taking different values on infinitely many of these orbits has infinitely many terminal values on sets of positive measure. Density therefore requires approximating such systems by ones where this does not occur. Both parts of the finitude claim enter the proof: finiteness bounds the number of colours, and almost-everywhere covering makes E null.

```lean
/-- A continuous function that never increases along orbits of `f`. -/
def IsEnergy {M : Type} [TopologicalSpace M] (f : M → M) (V : M → ℝ) : Prop :=
  Continuous V ∧ ∀ x, V (f x) ≤ V x

/-- One finite colouring of `M` and one Lebesgue-null set, both independent of the energy,
such that off the null set the terminal value of every energy is determined by the colour
of the initial point. -/
def FinitelyManyTerminalEnergies (n : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (Eu n) M] (f : M → M) : Prop :=
  ∃ (N : ℕ) (c : M → Fin N) (E : Set M), LebesgueNull n E ∧
    ∀ V : M → ℝ, IsEnergy f V → ∃ v : Fin N → ℝ, ∀ x : M, x ∉ E →
      Filter.Tendsto (fun m : ℕ => V (f^[m] x)) Filter.atTop (nhds (v (c x)))

/-- Systems with finitely many terminal energies are `C^r` dense among diffeomorphisms and
among self-maps of every closed manifold, for every `r ≥ 1`. -/
def Result : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Eu n) M]
    [IsManifold (modelWithCornersSelf ℝ (Eu n)) ((⊤ : ℕ∞) : WithTop ℕ∞) M]
    [CompactSpace M] [T2Space M] (r : ℕ∞), 1 ≤ r →
    (@Dense (DiffR n M r) (crTopology n M r)
      {f : DiffR n M r | FinitelyManyTerminalEnergies n (fun p : M => f p)}) ∧
    (@Dense (MapR n M r) (crMapTopology n M r)
      {f : MapR n M r | FinitelyManyTerminalEnergies n f.1})
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: NOT FOUND

NOTES:

**MATCH.**
- `IsEnergy` is "continuous and V(f x) ≤ V x".
- In `FinitelyManyTerminalEnergies`, N, c and E are quantified before V, and v after V. This is the order the English states.
- `LebesgueNull`, r ≥ 1 with ∞ allowed, every closed manifold, and the two density conclusions (diffeomorphisms and self-maps) all match. Flows are in the hypothesis, but the English does not claim them.
- The sentence "The colour determines the terminal value of every energy" drops "off the null set". The sentence just before it, and the definition, both include it.
- The remarks on the identity of the circle and on infinitely many sinks are side commentary and are correct.

**FROM_WILD.**
- *Is it known already?* I do not think so.
  - Suppose f has finitely many terminal energies, and let A be an attracting periodic orbit. There is a continuous Lyapunov function equal to 0 exactly on A, equal to 1 off its basin, and nonincreasing along orbits.
  - Its terminal value is 0 on basin(A) and 1 on the basin of every other sink. Basins of sinks are open, so they have positive measure, and two sinks cannot share a colour off E. So f has at most N sinks.
  - Result therefore implies that systems with finitely many sinks are C^r dense on every closed manifold, for all r ≥ 1. This includes surfaces inside Newhouse domains, where a residual set of systems has infinitely many sinks.
  - I know of no proof of that density, and the searches found none. Density of finite-attractor systems is presented as a conjecture in all sources found.
  - Conley theory, Kupka–Smale and the C^1 generic dichotomies (infinitely many classes, or finitely many attractors) do not give it. The C^1 surface results do not exclude approximation only by systems with infinitely many sinks.
- *Modelling loophole?* I saw none.
  - The topologies are the usual C^r ones and are not degenerate.
  - n = 0 is trivial, and the 1-dimensional diffeomorphism case is known (Morse–Smale), but the statement covers all n.
  - Both the a.e. covering and the finiteness are needed.
- *Decorative or restatement?* This is the strongest objection. The hypothesis enters through monotonicity of density, and the pointwise lemma (a continuous nonincreasing function is constant on a transitive invariant set) is short and soft. But the density is used in full generality over M, n and r, and it is the only source of the conclusion. The target property is different: it mentions no attractors, transitivity or basins, and does not visibly imply the hypothesis property. It is a genuine weakening, neither a special case nor a rephrasing. The mathematical depth added is modest.

**NOVELTY.** I ran three standard web searches and read result summaries, not full papers. They covered:
1. Palis finitude together with Lyapunov functions and finitely many limit values.
2. Density of systems with finitely many sinks or attractors in C^r.
3. Non-strict Lyapunov functions, the generalized recurrent set and Palis.

No source stated a uniform finite colouring that determines terminal values of all continuous energies, or a density statement of this kind. The ingredients are standard.

Nearest sources:
- Palis's conjecture: https://www.numdam.org/item/AST_2000__261__335_0.pdf
- Crovisier, on finiteness of chain recurrence classes away from tangencies (posed as a conjecture): https://arxiv.org/pdf/0912.2896
- Berger, families with robustly infinitely many sinks; concerns parameter typicality and does not contradict density: https://pdf.arxiv.org/pdf/1411.6441
- Berger, emergence and non-typicality of finiteness of attractors: https://arxiv.org/pdf/1609.08803
- Pujals–Sambarino, homoclinic tangencies and hyperbolicity for surface diffeomorphisms: https://arxiv.org/pdf/math/0005303
- Bernardi–Florio, when all Lipschitz Lyapunov functions are constant; single-system and no density: https://pdf.arxiv.org/pdf/1708.08757
- Li, Morse–Lyapunov functions constant on Morse sets: https://ar5iv.labs.arxiv.org/html/1003.0305

## 9pm verification (clean Lean rebuild + separate agent)
Clean rebuild, axiom gate and kernel replay passed.

Blind reading:
# What this Lean 4 / Mathlib code asserts

**This file proves nothing and assumes nothing.** It has no `theorem`, `axiom` or `sorry`. It only defines things, and two of those definitions are propositions: `Hypothesis` and `Result`. Each one is a statement that could be true or false, and nothing in the file says which. The rest of this note explains what those two statements mean once every definition is unfolded.

## Basic objects

- **`Eu n`** is ℝⁿ with the Euclidean (L²) norm and Lebesgue measure as `volume`. When n = 0 it is the one-point space, and `volume` gives that single point measure 1, not 0.
- **`DiffR n M r`** is the type of bijections g : M → M such that g and g⁻¹ are both `ContMDiff` of order r. Here r ∈ ℕ∞ is cast to `WithTop ℕ∞`, so r = ⊤ means C^∞, not analytic.
- **`MapR n M r`** is the type of C^r maps M → M. They need not be injective or surjective.
- **`localRep n x y g`** is the total function v ↦ φ_y(g(φ_x⁻¹(v))) from ℝⁿ to ℝⁿ.
  - φ_p is `chartAt p`, the one preferred chart the `ChartedSpace` instance assigns to p. Other atlas charts are never used.
  - For v outside φ_x.target, φ_x⁻¹(v) is an unspecified junk value.
  - If g(φ_x⁻¹ v) is outside φ_y.source, then φ_y(...) is also junk.

## `CloseOn f x y K k ε g`

This holds when both of the following are true:

1. g(z) ∈ φ_y.source for every z ∈ K.
2. For every z ∈ K, the operator norm of D^k(localRep g)(φ_x z) − D^k(localRep f)(φ_x z) is less than ε.

Points to note:

- `iteratedFDeriv` is the derivative taken on the whole space ℝⁿ. Where a function is not differentiable, the derivative is defined as 0.
- When k = 0 the condition is ‖φ_y(g z) − φ_y(f z)‖ < ε. This uses φ_x⁻¹(φ_x z) = z, which holds only because z is in the source.
- Nothing here requires K ⊆ φ_x.source. Without that, φ_x z is junk. The topologies below add this requirement themselves.

## The three topologies

**`crTopology`** (on `DiffR`) and **`crMapTopology`** (on `MapR`) are generated by sets of this form, where f is a diffeo or C^r map, x, y ∈ M, k ∈ ℕ with k ≤ r, and ε > 0 is real:

> U = { g : CloseOn f x y K k ε g }

with these conditions:
- K is compact.
- K ⊆ φ_x.source.
- f(K) ⊆ φ_y.source.

These sets are only a subbasis: the open sets are arbitrary unions of finite intersections of them. Some edge cases:

- K = ∅ gives U = everything.
- U always contains f itself, because the difference is 0 < ε.
- If r is finite, only derivatives up to order r are controlled.
- If r = ⊤, every finite k is allowed.

Why the junk values don't matter here:
- If g is C^r with r ≥ k, then near φ_x z the function localRep g is a genuine C^k map on an open set: φ_x.target is open and g is continuous, which keeps g near z inside the open set φ_y.source.
- So the global `iteratedFDeriv` agrees with the true derivative at the points being tested.

What this gives:
- It is the weak (compact-open) C^r topology, which on a compact M is the usual C^r topology.
- For diffeomorphisms, only g is compared, never g⁻¹.

**`crVecTopology`** has the same form, applied to the chart representative `vfRep`:

- `vfRep x X` is v ↦ mfderiv(φ_x)(p)(X(p)), where p = φ_x⁻¹(v). This is X pushed into the coordinates of chart φ_x.
- In Mathlib, X(p) is stored in the coordinates of φ_p, and mfderiv φ_x at p is the derivative of the transition map φ_x ∘ φ_p⁻¹. Composing them is therefore correct.
- If φ_x were not differentiable at p, mfderiv would be the junk value 0. Under `IsManifold` this cannot happen on the chart's source.

**`VecR n M r`** is a section X together with a proof that, for every x, `vfRep x X` is C^r on the open set φ_x.target. Off the target it is unconstrained junk, and it is never tested there.

## Measure and dynamics

**`LebesgueNull S`** holds when, for every x ∈ M, the outer Lebesgue measure of φ_x(S ∩ φ_x.source) is 0. Only the preferred charts are used, and S need not be measurable.

Degenerate cases:
- If n ≥ 1, a nonempty open set is not null.
- If n = 0, every point has measure 1, so `LebesgueNull S` holds exactly when S = ∅.
- If M = ∅, every S is null (the statement is vacuously true).

**`omegaSet f x`** is the set of cluster points of the sequence (fᵐx) for m ∈ ℕ, i.e. ⋂_N closure{fᵐx : m ≥ N}.

**`basin f A`** is the set of x with ω(x) ⊆ A. In a compact space ω(x) ≠ ∅, so a point cannot fall into every basin vacuously.

**`IsPalisAttractor f A`** requires all of the following:
- A ≠ ∅.
- A is compact.
- f(A) = A exactly (f maps A onto A).
- There is an x ∈ A with A ⊆ closure{fᵐx : m ≥ 0}. The orbit includes x itself (m = 0).
- The basin of A is not Lebesgue-null.

It does **not** require:
- that A attracts a neighbourhood of itself;
- that A is minimal;
- that it supports a physical/SRB measure;
- stochastic stability.

For example, A = M qualifies whenever f is surjective and has a dense forward orbit.

**`FiniteAttractors f`** says there is a finite family F of such sets A whose basins together cover M except for a null set. The members of F need not be disjoint and their basins may overlap. F = ∅ works only if M is null, which means only if M = ∅.

**Flows:**
- `IsFlowOf X φ`: for every p, φ(0, p) = p, and t ↦ φ(t, p) has derivative X at every real t, in Mathlib's chart convention.
  - Continuity in (t, p) and the group law φ(s+t) = φ(s) ∘ φ(t) are not stated.
  - For a C^1 field on a compact boundaryless M, existence and uniqueness of solutions make φ the unique global flow anyway.
- `flowBasin` is the continuous-time analogue of `basin`, using cluster points as t → +∞ over real t.
- `IsFlowAttractor` is the flow analogue of `IsPalisAttractor`:
  - φ_t(A) = A for **every** real t, including negative t.
  - Transitivity uses the forward half-orbit {φ(t, x) : t ≥ 0}.

## `Hypothesis`

Quantify over:
- every n ∈ ℕ, including n = 0;
- every `M : Type` (universe 0 only) carrying a topology and any charted-space structure modelled on ℝⁿ;
- with that structure a C^∞ manifold without boundary (`modelWithCornersSelf`);
- with M compact and Hausdorff.

M may be empty or disconnected. Connectedness, second countability and orientability are not assumed. Then, for every r ∈ ℕ∞ with r ≥ 1 (so r ∈ {1, 2, …, ∞}), all three of the following hold:

1. In the C^r topology on C^r diffeomorphisms of M, the set of f satisfying `FiniteAttractors` is dense.
2. The same holds for C^r self-maps of M.
3. In the C^r topology on C^r vector fields, the set of X that have some global flow φ satisfying `FlowFiniteAttractors` is dense.

Degenerate cases:
- **M = ∅:** each type has exactly one element, and F = ∅ works, so all three parts hold.
- **n = 0:** M is a finite discrete set. Every orbit is eventually periodic, and each periodic orbit is an attractor whose basin has measure ≥ 1, so all three parts hold.

This is a weak, topological form of Palis's global conjecture. It asks only for density and for finitely many transitive sets whose basins have positive measure and together cover almost everything. There are no physical measures and no stochastic stability.

## `Result`

Same quantifiers as `Hypothesis` (all n, all compact Hausdorff C^∞ manifolds M, all r ≥ 1). It asserts that, in the C^r topology, both of the following sets are dense: the diffeomorphisms f, and the C^r self-maps f, that satisfy:

> There exist:
> - N ∈ ℕ;
> - a colouring c : M → {0, …, N−1};
> - a Lebesgue-null set E ⊆ M.
>
> All three are chosen once, before any energy is given. Then for every continuous V : M → ℝ with V(f x) ≤ V(x) for all x, there is a table v : {0, …, N−1} → ℝ such that, for every x ∉ E, V(fᵐx) → v(c(x)) as m → ∞.

Notes:
- **The limit always exists.** V is continuous on a compact space, so it is bounded, and V(fᵐx) never increases. So the sequence converges for every x. The real content is that the limit depends only on c(x), with one null set E for all of the uncountably many V at once.
- **N = 0** is possible only when M = ∅.
- **Not trivial.** For f = id, every continuous V is an energy, so the property would force M \ E to be finite. That is impossible when n ≥ 1 and M ≠ ∅.
- **Parts 1 and 2 of `Hypothesis` imply `Result`.** Every energy is constant on each `IsPalisAttractor` set A. Let x₀ be a point whose orbit closure contains A, and let L = lim V(fᵐx₀). Since f(A) = A, x₀ = f(b) for some b ∈ A. Either the orbit of x₀ is a cycle, so V is constant on it, or b ∈ ω(x₀), which forces V(x₀) = L. Cluster points of the orbit also take the value L, because M is Hausdorff. Then, for x in the basin of A, the limit of V(fᵐx) equals that constant on the nonempty set ω(x) ⊆ A. So colour each x by an attractor whose basin contains it, and let E be the uncovered null set.
- **Flows are left out:** `Result` has no third part.

Referee:
MATCH: YES
FROM_WILD: YES
NOVELTY: NOT FOUND
NOTES:
- **Match.** The English claim says the same thing as `Result`. It covers C^r density for every r ≥ 1, including r = ∞, on every closed manifold, for both diffeomorphisms and self-maps. In both, one N, one colouring c and one null set E are fixed before any energy is chosen, and the energies are only weak (non-strict) continuous Lyapunov functions. Flows are correctly left out. The Lean statement quantifies over compact Hausdorff charted spaces in universe 0 and allows n = 0 and M = ∅. Compact plus locally Euclidean already gives second countability, so this is still "closed manifold" and does not change the meaning. The English does not overclaim.
- **From the wild part.** The proof uses the hypothesis in a real way: it is the only source of density. From the hypothesis, the systems with finitely many attractors are dense; each of them has the property; a superset of a dense set is dense. `Result` itself is not known to follow from current mathematics, for three reasons:
  - **Identity-type systems fail.** As the claim notes, for the identity on a circle every continuous function is an energy, so no finite colouring works.
  - **Infinitely many sinks fail.** Systems with infinitely many sinks whose basins have positive measure also fail. You can build an energy that is constant on each sink but takes infinitely many different values across them. Such systems are locally generic: Newhouse for C^r on surfaces, and Bonatti–Díaz for C^1 in dimension 3 and up.
  - **The density gap is the open part.** Density of the property inside those open sets is exactly the territory where Palis is open.
- **What C^1 theory gives.** It says energies are constant on homoclinic classes, since points homoclinically related in both directions must have equal energy. It does not give finitely many classes, and it does not give Lebesgue-a.e. statements about where orbits end up.
- **Strength of the result.** It is a strict weakening of parts 1–2 of the hypothesis, not a restatement or special case. The new step is the lemma that a weak energy is constant on any set A with f(A) = A that has a dense forward orbit, which is correct and non-trivial.
- **Referee caveat.** The step from the hypothesis to the result is shallow. It is "finitely many attractors ⇒ every Lyapunov function has finitely many limit values a.e.", a near-immediate repackaging. So the result is about as strong as a corollary can be while still resting on the conjecture, but it is not deep. I count it as resting on the wild part because the density comes only from the conjecture and the weaker statement is not known independently. A stricter rule that discards shallow corollaries would reject it.
- **Novelty.** Two searches found no statement of this "one finite colouring determines every terminal energy" form as a corollary of Palis. Both searches:
  - "Palis conjecture finitely many attractors Lyapunov function terminal values dense consequence"
  - "Lyapunov function constant on attractor finitely many attractors basins full Lebesgue measure finitely many values limit"

  The hits were Palis's original paper, papers on finitude of attractors, and work on Morse–Lyapunov functions that are constant on Morse sets. None states this result. It is folklore-adjacent: anyone who knows Conley theory would see it quickly.
- Sources:
  - [Palis, Astérisque 261](https://www.numdam.org/item/AST_2000__261__335_0.pdf)
  - [Palis mp_arc 99-235](https://web.ma.utexas.edu/mp_arc-bin/mpa?yn=99-235)
  - [Palis notes (Stony Brook)](https://www.math.stonybrook.edu/~mlyubich/Archive/Real%20Dynamics/One%20Dimentional/palis.pdf)
  - [arXiv 1706.08684](https://arxiv.org/pdf/1706.08684)
  - [arXiv math/0105143](https://arxiv.org/pdf/math/0105143)
  - [arXiv 0904.4393](https://arxiv.org/pdf/0904.4393)
  - [arXiv 1401.0232](https://arxiv.org/pdf/1401.0232)
  - [arXiv 1001.1576](https://ar5iv.labs.arxiv.org/html/1001.1576)
  - [arXiv 1003.0305](https://ar5iv.labs.arxiv.org/html/1003.0305)
