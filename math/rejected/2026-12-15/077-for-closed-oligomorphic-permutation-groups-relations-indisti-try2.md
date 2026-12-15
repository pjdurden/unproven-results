# For closed oligomorphic permutation groups, relations indistinguishable from a given one in all finite comparison games form countably many or exactly continuum many orbits

- Hypothesis: #77 Vaught conjecture ([file](../../hypotheses/077-vaught-conjecture.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-15
- Status: REJECTED
- Lean: [077-for-closed-oligomorphic-permutation-groups-relations-indisti-try2.lean](077-for-closed-oligomorphic-permutation-groups-relations-indisti-try2.lean)

## Result

Let G be a group of permutations of ℕ that is

- **closed**: a permutation that agrees with some member of G on each finite set belongs to G;
- **oligomorphic**: for each n, G has finitely many orbits on n-tuples.

Examples are the full symmetric group, the order automorphisms of ℚ and the automorphism group of the Rado graph, after numbering the underlying set.

Fix k and a k-ary relation A on ℕ. Compare A with another k-ary relation B by a game. In each round one player picks a point on either side, and the other player answers with a point on the other side. The second player survives if, after every round, the two chosen tuples lie in the same G-orbit and A and B look the same on them. Call B indistinguishable from A if the second player can survive every game of finite length.

**Claim.** The relations B indistinguishable from A form either at most countably many G-orbits or exactly continuum many.

The statement mentions only permutation groups, relations and finite games. It contains no languages, theories or models.

## How it follows from the hypothesis

1. **Language.** Build a countable language with one n-ary symbol for each G-orbit on n-tuples, and one k-ary symbol for the relation. Each B gives a structure on ℕ (`Car G B`).
2. **Isomorphism equals orbit.** An isomorphism between the structures of B and C preserves all orbits on tuples, so it agrees with members of G on finite sets. Closedness puts it in G (`moved_of_iso`). The converse is direct (`iso_of_moved`).
3. **Games to sentences.** By induction on formulas, each formula is preserved by all sufficiently long games (`formula_inv`).
4. **Sentences to games.** By induction on length, finitely many formulas decide survival for r rounds (`detect`). This uses the finiteness of the number of orbits. So indistinguishable means satisfying the same sentences.
5. **Categoricity.** Let N be any countable model of the theory of A's structure. Orbit symbols in N satisfy totality, uniqueness, reindexing and extension. A back-and-forth construction gives a bijection ℕ → N preserving orbit symbols (`exists_bij`). Pulling back the last symbol shows that N is the structure of some B, and B is indistinguishable from A by step 4.
6. **Counting.** Steps 2 to 5 give a bijection between the orbits in question and the isomorphism classes of countable models of one complete theory. The hypothesis applies to that theory, and the dichotomy transfers back.

## Why the hypothesis is needed

Steps 1 to 5 only identify two sets. They give no information about their size, and the exclusion of intermediate cardinals comes entirely from the hypothesis in step 6.

The result is not confined to a tame case. For G the full symmetric group and k = 2, it says that the directed graphs on ℕ elementarily equivalent to a given one number at most ℵ₀ or exactly continuum up to isomorphism. That is Vaught's dichotomy for infinite models in the language of one binary relation.

As with the hypothesis itself, the dichotomy is automatic under the continuum hypothesis, so its content lies in the case where CH fails. If the counterexample reported in the review of the earlier attempt is correct, the hypothesis fails in that case, and this implication then gives the result only under CH.

```lean
/-- Two `n`-tuples lie in the same orbit of the permutation group `G`. -/
def SameOrbit (G : Subgroup (Equiv.Perm ℕ)) {n : ℕ} (x y : Fin n → ℕ) : Prop :=
  ∃ g ∈ G, ∀ i, g (x i) = y i

/-- `G` has finitely many orbits on `n`-tuples, for every `n`. -/
def Oligomorphic (G : Subgroup (Equiv.Perm ℕ)) : Prop :=
  ∀ n : ℕ, ∃ s : Finset (Fin n → ℕ), ∀ x : Fin n → ℕ, ∃ y ∈ s, SameOrbit G y x

/-- `G` is closed in the topology of pointwise convergence: a permutation which agrees on
every finite set with a member of `G` belongs to `G`. -/
def ClosedGroup (G : Subgroup (Equiv.Perm ℕ)) : Prop :=
  ∀ f : Equiv.Perm ℕ, (∀ s : Finset ℕ, ∃ g ∈ G, ∀ a ∈ s, g a = f a) → f ∈ G

/-- Append one more point to a tuple. -/
def addPoint {M : Type} {m : ℕ} (x : Fin m → M) (a : M) : Fin (m + 1) → M :=
  Fin.snoc (α := fun _ => M) x a

/-- The tuples `x` and `y` are in the same `G`-orbit, and the relation `A` looks the same
on `x` as the relation `B` does on `y`. -/
def SameLook (G : Subgroup (Equiv.Perm ℕ)) {k m : ℕ} (A B : Set (Fin k → ℕ))
    (x y : Fin m → ℕ) : Prop :=
  SameOrbit G x y ∧
    ∀ σ : Fin k → Fin m, ((fun i => x (σ i)) ∈ A ↔ (fun i => y (σ i)) ∈ B)

/-- The second player can survive `r` more rounds of the comparison game between `A` and `B`
from the position `(x, y)`. In a round the first player adds a point on either side and the
second player answers on the other side. -/
def Survives (G : Subgroup (Equiv.Perm ℕ)) {k : ℕ} (A B : Set (Fin k → ℕ)) :
    ℕ → (m : ℕ) → (Fin m → ℕ) → (Fin m → ℕ) → Prop
  | 0, _, x, y => SameLook G A B x y
  | r + 1, m, x, y => SameLook G A B x y ∧
      (∀ a : ℕ, ∃ b : ℕ, Survives G A B r (m + 1) (addPoint x a) (addPoint y b)) ∧
      (∀ b : ℕ, ∃ a : ℕ, Survives G A B r (m + 1) (addPoint x a) (addPoint y b))

/-- The second player can survive every game of finite length between `A` and `B`, starting
from the empty position (`x` and `y` are the empty tuple). -/
def Indist (G : Subgroup (Equiv.Perm ℕ)) {k : ℕ} (A B : Set (Fin k → ℕ)) : Prop :=
  ∀ (r : ℕ) (x y : Fin 0 → ℕ), Survives G A B r 0 x y

/-- Some member of `G` carries the relation `B` onto the relation `C`. -/
def Moved (G : Subgroup (Equiv.Perm ℕ)) {k : ℕ} (B C : Set (Fin k → ℕ)) : Prop :=
  ∃ g ∈ G, ∀ x : Fin k → ℕ, (x ∈ B ↔ (fun i => g (x i)) ∈ C)

/-- The `G`-orbits of relations indistinguishable from `A`. -/
def RelationOrbits (G : Subgroup (Equiv.Perm ℕ)) {k : ℕ} (A : Set (Fin k → ℕ)) : Type :=
  Quot (fun B C : {B : Set (Fin k → ℕ) // Indist G A B} => Moved G B.1 C.1)

/-- For a closed oligomorphic permutation group `G` of `ℕ` and any `k`-ary relation `A`, the
relations that no finite comparison game separates from `A` form at most countably many, or
exactly continuum many, `G`-orbits. -/
def Result : Prop :=
  ∀ G : Subgroup (Equiv.Perm ℕ), ClosedGroup G → Oligomorphic G →
    ∀ (k : ℕ) (A : Set (Fin k → ℕ)),
      Cardinal.mk (RelationOrbits G A) ≤ Cardinal.aleph0 ∨
      Cardinal.mk (RelationOrbits G A) = Cardinal.continuum
```

## Check report (separate AI call)
Lean did not accept a proof:
Proof.lean failed (line numbers include a 6-7 line header):
Proof.lean:79:2: warning: Try this: 
  haveI̵

The goal is a proposition, so `have` is preferred over `haveI`.
The difference between `have` and `haveI` is that `haveI` inlines the value.
But this is not relevant for proofs because of proof irrelevance.

Note: This linter can be disabled with `set_option linter.style.haveILetI false`
Proof.lean:82:2: warning: Try this: 
  haveI̵

The goal is a proposition, so `have` is preferred over `haveI`.
The difference between `have` and `haveI` is that `haveI` inlines the value.
But this is not relevant for proofs because of proof irrelevance.

Note: This linter can be disabled with `set_option linter.style.haveILetI false`
Proof.lean:93:2: warning: Try this: 
  haveI̵

The goal is a proposition, so `have` is preferred over `haveI`.
The difference between `have` and `haveI` is that `haveI` inlines the value.
But this is not relevant for proofs because of proof irrelevance.

Note: This linter can be disabled with `set_option linter.style.haveILetI false`
Proof.lean:146:2: warning: Try this: 
  haveI̵

The goal is a proposition, so `have` is preferred over `haveI`.
The difference between `have` and `haveI` is that `haveI` inlines the value.
But this is not relevant for proofs because of proof irrelevance.

Note: This linter can be disabled with `set_option linter.style.haveILetI false`
Proof.lean:366:2: warning: Try this: 
  haveI̵

The goal is a proposition, so `have` is preferred over `haveI`.
The difference between `have` and `haveI` is that `haveI` inlines the value.
But this is not relevant for proofs because of proof irrelevance.

Note: This linter can be disabled with `set_option linter.style.haveILetI false`
Proof.lean:437:6: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
Proof.lean:438:6: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
Proof.lean:437:6: warning: Unused tactic linter: `exact FirstOrder.Language.Equiv.realize_sentence e φ` is never executed.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
Proof.lean:438:6: warning: Unused tactic linter: `exact e.toElementaryEmbedding.map_sentence φ` is never executed.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
Proof.lean:691:59: error: don't know how to synthesize implicit argument `G`
  @carCountable (?m.46 toModel A B this) k ↑B
context:
G : Subgroup (Equiv.Perm ℕ)
k : ℕ
A : Set (Fin k → ℕ)
B : { B // Indist G A B }
this : Car G ↑B ⊨ (orbLang G k).completeTheory (Car G A)
⊢ Subgroup (Equiv.Perm ℕ)
Proof.lean:702:8: error: Type mismatch
  iso_of_moved h
has type
  Nonempty (Car G ↑B ≃[orbLang G k] Car G ↑C)
but is expected to have type
  CountableModelIsoRel ((orbLang G k).completeTheory (Car G A)) (toModel A B) (toModel A C)
Proof.lean:711:60: error: Application type mismatch: The argument
  e
has type
  ↑↑(toModel A B) ≃[orbLang G k] ↑↑(toModel A C)
but is expected to have type
  Car G ↑B ≃[orbLang G k] Car G ↑C
in the application
  moved_of_iso hG e
Proof.lean:713:4: warning: Try this: 
  haveI̵

The goal is a proposition, so `have` is preferred over `haveI`.
The difference between `have` and `haveI` is that `haveI` inlines the value.
But this is not relevant for proofs because of proof irrelevance.

Note: This linter can be disabled with `set_option linter.style.haveILetI false`
Proof.lean:719:77: error: Application type mismatch: The argument
  e
has type
  Car G B ≃[orbLang G k] ↑↑N
but is expected to have type
  ↑↑(toModel A ⟨B, hB⟩) ≃[orbLang G k] ↑↑N
in the application
  Nonempty.intro e
Proof.lean:723:2: warning: Try this: 
  haveI̵

The goal is a proposition, so `have` is preferred over `haveI`.
The difference between `have` and `haveI` is that `haveI` inlines the value.
But this is not relevant for proofs because of proof irrelevance.

Note: This linter can be disabled with `set_option linter.style.haveILetI false`

