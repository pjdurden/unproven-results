# No clock in a closed universe: every divisible-time evolution of prepared states is frozen

- Hypothesis: #22 A closed universe has only one quantum state ([file](../../hypotheses/022-a-closed-universe-has-only-one-quantum-state.md), [Lean](../../formal/H022.lean))
- Date: 2026-12-15
- Status: PROVED IN LEAN from the hypothesis (no extra axioms); Lean also proves a world where the result fails, so the modelling assumptions alone do not give it; not reviewed by a human
- Lean: [022-no-clock-in-a-closed-universe-every-divisible-time-evolution.lean](022-no-clock-in-a-closed-universe-every-divisible-time-evolution.lean)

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
