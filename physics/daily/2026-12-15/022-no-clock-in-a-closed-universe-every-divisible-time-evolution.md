# No clock in a closed universe: every divisible-time evolution of prepared states is frozen

- Hypothesis: #22 A closed universe has only one quantum state ([file](../../hypotheses/022-a-closed-universe-has-only-one-quantum-state.md), [Lean](../../formal/H022.lean))
- Date: 2026-12-15
- Status: PROVED IN LEAN from the hypothesis (no extra axioms); Lean also proves a world where the result fails, so the modelling assumptions alone do not give it; not reviewed by a human; rebuilt and re-read at 9pm
- Lean: [022-no-clock-in-a-closed-universe-every-divisible-time-evolution.lean](022-no-clock-in-a-closed-universe-every-divisible-time-evolution.lean)
- Paper (preprint): [022-no-clock-in-a-closed-universe-every-divisible-time-evolution.pdf](022-no-clock-in-a-closed-universe-every-divisible-time-evolution.pdf) ([LaTeX source](022-no-clock-in-a-closed-universe-every-divisible-time-evolution.tex)), DOI [10.5281/zenodo.25472119](https://doi.org/10.5281/zenodo.25472119)

## Result

Take any evolution law of a closed universe with these three properties:

- It sends prepared states to prepared states.
- It preserves all equal-time overlaps `G`.
- It composes correctly in time, where the composition law is only required up to null states.

Time may be any abelian group in which every duration can be halved, such as the rationals or the reals. No continuity, invertibility or Hamiltonian is assumed.

Then every two-time overlap equals the time-zero overlap:

`G(U_s a, U_t b) = G(a, b)` for all times `s, t` and all preparations `a, b`.

The two times are unrelated, so evolving one state and not the other cannot be detected by any overlap. No prepared state can serve as a clock, not even through a phase.

## How it follows from the hypothesis

1. **Rank one gives exchange identities.** If a matrix has rank at most 1, all its columns are multiples of one vector, so `A i j * A k l = A i l * A k j`. Applied to the Gram matrix of four preparations, this gives `G(a,b) G(c,d) = G(a,d) G(c,b)`. The same identity holds for `Re G`.
2. **Overlaps are real.** Use the identity for `G` and for `Re G` on the pair `a, b`, together with Hermiticity. The first gives `(Re G(a,b))² + (Im G(a,b))² = G(a,a) G(b,b)`. The second gives `(Re G(a,b))² = G(a,a) G(b,b)`. Hence `Im G(a,b) = 0`, and `G` is symmetric.
3. **Zero-norm states are null.** If `G(x,x) = 0`, the exchange identity and symmetry give `G(x,c)² = 0` for every `c`.
4. **Every symmetry squares to the identity.** Let `φ` preserve overlaps, and set `y = φ(a)`, `x = φ(φ(a))`. Preservation and symmetry give `G(x,y) = G(y,a) = G(a,y)`. Two exchange identities then give `G(x,c) G(y,y) = G(a,c) G(y,y)`. If `G(y,y) ≠ 0`, cancel it. If `G(y,y) = 0`, both `x` and `a` have zero norm, and step 3 applies. So `φ(φ(a))` and `a` are the same state.
5. **Halving time freezes evolution.** Write `t = s + s`. Then `U_t` acts as `U_s` applied twice, which is the identity by step 4.
6. **Two-time overlaps.** Apply step 5 to the first slot, then use symmetry and apply it to the second slot.

A single discrete symmetry can still act as an overall sign. The ability to halve time is what removes that last freedom.

## Why the hypothesis is needed

The theorem `needs` builds a world with a working clock. Label the preparations by rational numbers `q`, and let the state labelled `q` be `exp(iπq)` in a one-dimensional complex space. Shifting `q` by `t` preserves all equal-time overlaps and composes exactly. Yet evolving one state by one unit of time while leaving the other alone changes their overlap from `1` to `-1`.

That world already has a one-dimensional complex Hilbert space. Dimension one alone therefore does not stop the clock. The wild claim that the space is also real is indispensable.

```lean
/-- An evolution law for prepared states, with times in an abelian group `T`.
  `U t a` is the preparation obtained from `a` after time `t`. -/
structure Evolution (w : World) (T : Type) [AddCommGroup T] where
  U : T → ℕ → ℕ
  /-- equal-time overlaps are preserved -/
  overlap : ∀ (t : T) (a b : ℕ), w.G (U t a) (U t b) = w.G a b
  /-- evolving by `t` and then by `s` gives the same state as evolving by `s + t`,
      up to null states -/
  comp : ∀ (s t : T) (a c : ℕ), w.G (U (s + t) a) c = w.G (U s (U t a)) c

/-- For every evolution law whose durations can be halved, all two-time overlaps
  equal the overlaps at time zero. -/
def Result (w : World) : Prop :=
  ∀ (T : Type) [AddCommGroup T], (∀ t : T, ∃ s : T, s + s = t) →
    ∀ (E : Evolution w T) (s t : T) (a b : ℕ),
      w.G (E.U s a) (E.U t b) = w.G a b
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: NOT FOUND

NOTES:

**Match**
- The displayed claim is the Lean `Result`. It covers every abelian group `T` with halving, every label map preserving equal-time overlaps, composition only up to null states, and independent `s, t, a, b`. Not assuming continuity, invertibility or a Hamiltonian is also accurate.
- The loose part is the gloss "No clock in a closed universe" / "No prepared state can serve as a clock". It holds only if a clock means an overlap that changes under such an evolution.
- `Result` says nothing about relational (Page–Wootters) clocks, observer-relative time, or evolutions that don't map preparations to preparations. Discrete time (`T = ℤ`) still allows a sign flip. The text mostly concedes this, but the headline should be narrowed.

**From wild**
- `Result` does not follow from the `World` axioms. With `G = deltaK`, let ℚ act on labels by translation through a bijection ℕ ≅ ℚ. Overlaps are preserved and composition is exact, but two-time overlaps change.
- Complex dimension one is not enough either. The state `exp(iπq)` gives a valid counterexample, so reality does real work, and reality is part of the wild claim.
- It is not a restatement. The hypothesis has no dynamics, and it is used on arbitrary preparations.
- **Redundant clauses:** (iii) with positivity already implies (ii). Rank ≤ 1 of `Re G` gives `(Re G(a,b))² = G(a,a)G(b,b) ≥ |G(a,b)|²`, so `G` is real and has rank ≤ 1. Clause (i), nonzero norm, is not needed. The working input is "the real span is at most one-dimensional".
- **Depth is low:** isometries of a real line are ±1, and a divisible group has no nontrivial homomorphism to {±1}. The extra content is handling null states and composition up to null states.
- **Physics caveat:** closed-universe evolution is already frozen by the Hamiltonian constraint in standard canonical gravity. The physical slogan is therefore less surprising than the theorem's dependence on the hypothesis suggests.

**Novelty**
- I did not find the exact statement: reality plus divisible time removes the leftover phase or sign, so all two-time overlaps are constant. The surrounding idea is known, so this is a small refinement and should cite the work below.
- https://arxiv.org/html/2506.21489 is the closest. It says that with one state "it is impossible to construct a nontrivial unitary operator other than a pure phase". That is the complex version. I found no discussion of reality in the part I read.
- https://www.alphaxiv.org/abs/2604.00139 says a one-dimensional space "allows for no evolution, no entropy, and no information processing". It has no reality condition and no two-time theorem.
- https://arxiv.org/html/2501.02359v2 (Harlow–Usatyuk–Zhao) is the source of "one-dimensional and real", with reality coming from gauged CRT. I found no frozen-evolution or clock theorem in the part I read.
- https://arxiv.org/html/2511.20747 came up only as a search result. Its snippet says boundary time evolution does not become ordinary Hamiltonian evolution in the baby-universe sector.
- **Searches run:**
  - one-dimensional closed-universe Hilbert space with trivial Hamiltonian or clock
  - real one-dimensional space with gauged CRT and frozen phase
  - O(1) one-parameter or divisible groups and real quantum mechanics
  - baby universes with trivial evolution, real inner product and ±1 sign
- **Limits:** page contents were read through an automated summariser. Only about the first 100,000 characters of 2501.02359 and 2506.21489 were covered, so the Harlow–Usatyuk–Zhao Discussion section was not checked. NOT FOUND is not proof of absence.

**Worth keeping?** Yes, marginally, as a short lemma. Its point is that reality, not just dimension one, removes the last phase. It is not a major result.

## 9pm verification (clean Lean rebuild + separate agent)
Clean rebuild, axiom gate and kernel replay passed.

Blind reading:
I did this by reading only and haven't compiled it. The paste has no `import Mathlib`, so it won't compile as is.

## Bottom line

- The file proves two main theorems: some `World` satisfies `Hypothesis`, and some `World` does not.
- **`Result` is only a definition.** Nothing in the file proves it, refutes it, or links it to `Hypothesis`. The apparent headline claim, `∀ w, Hypothesis w → Result w`, is never stated. It is true, and I give a proof below.
- The perturbative data `pert` is irrelevant to `Hypothesis`, `Evolution` and `Result`.

## Definitions

**`prepGram K f`, `prepReGram K f`.** For any `K : ℕ → ℕ → ℂ`, any `k` and any `f : Fin k → ℕ`, these are the k×k matrices with entries `K (f i) (f j)` and `Re K (f i) (f j)`. `f` may repeat labels, and `k = 0` gives the empty matrix.

**`World`.** A world consists of two functions `pert, G : ℕ → ℕ → ℂ` with two conditions:

- **`pert_indep`:** for every `k` there is an injective `f : Fin k → ℕ` whose `pert` Gram matrix is positive definite.
  - `f` may depend on `k`, and the families need not be nested.
  - `k = 0` is trivial.
  - Injectivity is redundant, because a repeated label makes the matrix singular.
  - `pert` need not be Hermitian or positive semidefinite outside the chosen families, so it need not be an inner product overall.
- **`G_psd`:** for every `k` and every `f`, repeats allowed, the `G` Gram matrix is Hermitian positive semidefinite.
  - So `G b a = conj (G a b)`, `G a a` is real and ≥ 0, and Cauchy–Schwarz holds.
  - `G` may be identically zero.

No condition relates `pert` to `G`. "Nonperturbative correction", "wormholes" and "path integral" appear only in comments.

**`Hypothesis w`.** This is the conjunction of:

1. Some label `a` has `G a a ≠ 0` (equivalently `> 0`).
2. Every finite `G` Gram matrix has complex rank ≤ 1.
3. Every finite `Re G` Gram matrix has real rank ≤ 1.

Given `G_psd`, this is equivalent to the following: **there is a function `r : ℕ → ℝ`, not identically zero, with `G a b = r a * r b` for all `a, b`.**

- Clause 2 is redundant. Vectors whose real span has dimension ≤ 1 also have complex span of dimension ≤ 1.
- Given clause 2, clause 3 says exactly that every `G a b` is real.
- Clause 1 only excludes `G = 0`. Individual `r a` may be zero (null states) or negative.
- "Real" is a property of the labelled family, not of the Hilbert space. A common phase on all states changes nothing, but rephasing states individually can break clause 3. The header's unqualified "basis- and phase-invariant" is therefore too strong.

**`Evolution w T`.** For an additive abelian group `T`, this is a map `U : T → ℕ → ℕ` satisfying:

- **`overlap`:** `G (U t a) (U t b) = G a b` for all `t, a, b`.
- **`comp`:** `G (U (s+t) a) c = G (U s (U t a)) c` for all `s, t, a, c`. This is equality modulo null states, not equality of labels.

Points to note:

- `U 0 = id` is not assumed, but it follows modulo null states.
- `T` has no order, topology or continuity condition, so calling it "time" is interpretation.
- `U` must send each prepared state to another prepared state, phase included. This is a strong restriction. If the space is one-dimensional and real, a generic phase `e^{-iEt}` cannot be represented at all.
- An evolution always exists, namely `U t a = a`.

**`Result w`.** For every `T : Type` (universe 0 only) with an abelian group structure in which every `t` equals `s + s` for some `s`, every evolution `E`, and all `s, t, a, b`: `G (U s a) (U t b) = G a b`.

- This is equivalent to saying that every such evolution fixes every state modulo null states. It does not say `U t a = a` as labels.
- The halves need not be unique. Allowed groups include the trivial group, ℚ, ℝ and finite groups of odd order. ℤ and ℤ/2 are excluded.
- For the trivial group, the statement is just `overlap`.
- `Hypothesis` is not a premise of `Result`.

## What is proved

- **`prepGram_featKernel`, `featKernel_psd`, `featKernel_rank`:** for `K a b = Σ_{m<r} v a m * conj (v b m)`, every finite Gram matrix equals `V Vᴴ`, is positive semidefinite, and has rank ≤ `r`. If `r = 0`, the sum is empty and `K = 0`. If `k = 0`, the matrix is empty with rank 0.
- **`deltaK_indep`:** the Kronecker delta satisfies `pert_indep`, using labels `0, …, k−1`.
- **`sat`:** at least one world satisfies `Hypothesis`. The witness has `pert = δ` and `G a b = 1` for all `a, b`, so all prepared states are identical modulo null states.
- **`notAlways`:** at least one world fails `Hypothesis`.
  - The witness has `G 0 0 = 1`, `G 0 b = −i` and `G a 0 = i` for `a, b ≠ 0`, and `G a b = 1` for `a, b ≠ 0`.
  - It fails only clause 3: on labels 0 and 1, `Re G` is the 2×2 identity, which has rank 2.
  - The theorem's *statement* does not say which clause fails. The docstring's "complex one-dimensional but not real" describes the witness only. `G = 0` would prove the same statement.

## Status of `Result` (my analysis, not in the file)

- **`Hypothesis w → Result w` is true.**
  1. Write `G a b = r a * r b`. `overlap` forces `r (U t a) = ε(t) * r a`, with `ε(t) = ±1` independent of `a`.
  2. `comp` makes `ε` a homomorphism.
  3. If `t = s + s`, then `ε(t) = ε(s)² = 1`.
- **So the content is small:** a 2-divisible group has no nontrivial homomorphism to {±1}. The one-dimensional real hypothesis has already reduced evolution to a sign.
- **Halving is needed.** With `T = ℤ` and `r` taking both values ±1, an evolution can flip the sign at each step.
- **`Result` is not true in every world.** Take `G = δ`, identify ℕ with ℚ, and let `T = ℚ` act by translation. Then `G (U 1 a) (U 0 a) = 0`, but `G a a = 1`.
- **Realness is needed.** Label states by the phases `e^{2πiq}` for `q ∈ ℚ`, and let `T = ℚ` act by multiplication. The space is complex one-dimensional, yet `Result` fails.
- **The converse fails.** `Result` holds for `G = 0`, and also for the `notAlways` witness: the only phase mapping the set {1, i} into itself is 1. So that witness does not show that `Result` can fail.

## Junk values

There is no division, natural subtraction, `Inhabited` default or partial function. `Matrix.rank` is applied only to finite matrices over ℂ or ℝ, so `finrank`'s junk value 0 for infinite dimension never arises. The only degenerate cases are the `k = 0`, `r = 0`, `G = 0`, null-state and trivial-`T` cases described above.

Referee:
MATCH: YES
FROM_WILD: YES
NOVELTY: NOT FOUND
NOTES: Worth keeping, but only just: it is correct and depends on the hypothesis, but it is thin. The exact theorem did not turn up, though most of its physical message is already published.

**MATCH**
- The core English claim is the Lean statement. It covers any abelian group with halving, any evolution preserving equal-time overlaps and composing up to null states, all `s, t, a, b`, and the conclusion `G(U_s a, U_t b) = G(a, b)`.
- The English correctly says that composition holds only up to null states, and that discrete time can still give a sign flip.
- "No clock in a closed universe" is acceptable only as a gloss on that statement. It must not be read as excluding:
  - clocks with integer time steps, where a sign flip survives;
  - relational or observer-based clocks;
  - evolutions that take prepared states outside the prepared family.
- "No invertibility is assumed" is true but slightly flattering. Because `T` is a group, the composition and overlap laws already make each `U_t` invertible up to null states.
- "Time" is an interpretation. The Lean has no Hamiltonian, constraint or continuity.

**FROM_WILD**
- The Result is false in general. With `G = δ` and ℚ acting by translation, it fails, so the modelling assumptions alone do not give it.
- Both wild parts are used. Dimension one reduces evolution to a phase, and reality reduces the phase to ±1.
- Dropping only reality breaks the Result. The states `exp(iπq)` with rational shifts are a valid counterexample.
- It is not a restatement, because the hypothesis says nothing about evolution. Halving is a separate and necessary ingredient.
- Two weaknesses:
  - After the hypothesis is applied, all that remains is that a group with halving has no nontrivial homomorphism to {±1}.
  - What reality adds over dimension one is the removal of a phase common to all states. That phase shows up only when states at different times are compared, and the model assumes such overlaps are meaningful.

**NOVELTY**
- I ran four web searches, covering:
  - one-dimensional real closed-universe Hilbert spaces with trivial evolution or no clock;
  - sign symmetries and two-time overlaps;
  - O(1) and divisible groups in real quantum mechanics;
  - the "pure phase" argument.
- No source stated the exact theorem: reality plus divisible time removes even the phase from two-time overlaps.
- The closest prior art should be cited:
  - https://arxiv.org/abs/2506.21489 ("Observers and Timekeepers") says that with only one state it is impossible to construct a nontrivial unitary "other than a pure phase, indicating the absence of a nontrivial time evolution." This is the headline claim up to a phase, so the new part is only the removal of that phase.
  - https://arxiv.org/abs/2501.02632 says that in the one-dimensional case "all observables are trivially multiples of the identity", and that Wheeler–DeWitt evolution is pure gauge. Frozen evolution in a closed universe is therefore expected on other grounds too.
  - https://arxiv.org/abs/2501.02359 (Harlow–Usatyuk–Zhao) gives the one-dimensional and real claim, with reality coming from gauged CRT. I found no discussion of evolution or clocks in the part I could read.
- **Search limits:** I read only the first 100,000 characters of each of these three papers. I could not open https://link.springer.com/article/10.1007/JHEP10(2025)166, which a search summary describes as treating the one-dimensional real space in each α-sector. NOT FOUND therefore means not found in this search, not proven new.
- **If kept:** present it as a sharpening of the known "only a pure phase" remark, not as the discovery that closed universes have no clock.
