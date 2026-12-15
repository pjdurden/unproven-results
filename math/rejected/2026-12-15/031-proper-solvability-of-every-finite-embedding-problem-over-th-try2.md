# Proper solvability of every finite embedding problem over the maximal abelian extension of Q

- Hypothesis: #31 Shafarevich freeness conjecture ([file](../../hypotheses/031-shafarevich-freeness-conjecture.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-15
- Status: REJECTED
- Lean: [031-proper-solvability-of-every-finite-embedding-problem-over-th-try2.lean](031-proper-solvability-of-every-finite-embedding-problem-over-th-try2.lean)

## Result

Assume only that `Gal(Q̄/Q^ab)` is not topologically finitely generated (no finite set of automorphisms generates a dense subgroup). Then every finite embedding problem over `Q^ab` has a **proper** solution: for every surjection `π : A ↠ B` of finite groups and every continuous surjection `φ : Gal(Q̄/Q^ab) ↠ B`, there is a continuous **surjection** `ψ : Gal(Q̄/Q^ab) ↠ A` with `π ∘ ψ = φ`.

In field language: given a finite Galois extension `L/Q^ab` with group `B` and any finite group `A` surjecting onto `B`, there is a finite Galois extension `M/Q^ab` containing `L` with group `A`, inducing the given surjection on restriction. This is the surjective ("proper") form, not the weak form: the solution realizes all of `A`, so the whole tower is produced, not merely a lift of the classifying map.

## How it follows from the hypothesis

1. Freeness supplies `X`, `ι : X → G` with: every open subgroup omits only finitely many `ι x`; `⟨range ι⟩` is dense; and each finitely supported `f : X → H` into a finite group extends to a unique continuous `φ_f : G → H`.
2. If `X` were finite, `range ι` would be a finite set generating a dense subgroup, i.e. `G` topologically finitely generated, contrary to the assumption. So `X` is infinite.
3. `ker φ` is open, because `φ` is locally constant and `ker φ` is the preimage of the point `1`. Hence by the convergence clause `S := {x | φ(ι x) ≠ 1}` is finite.
4. `X \ S` is infinite, so the finite group `ker π` embeds into it: pick an injection `k : ker π ↪ X` with `φ(ι (k c)) = 1` for all `c`.
5. Define `g : X → A`: on `S` take a `π`-preimage of `φ(ι x)`; at `k c` take `c`; elsewhere take `1`. Then `g` has finite support, `π ∘ g = φ ∘ ι` pointwise (on `X \ S` both sides are trivial because `c ∈ ker π`), and `range g ⊇ ker π`.
6. The universal property applied to `A` and `g` gives a continuous `ψ : G → A` with `ψ(ι x) = g x`.
7. `π ∘ ψ = φ`: both are continuous homomorphisms into `B` taking the value `φ(ι x)` at `ι x` (for `π ∘ ψ` by step 5), and the *uniqueness* clause applied to `B` and the finitely supported map `φ ∘ ι` forces them equal.
8. `ψ` is surjective: given `a ∈ A`, surjectivity of `φ` gives `γ` with `φ γ = π a`, so `π (ψ γ) = π a` by step 7, whence `a · (ψ γ)⁻¹ ∈ ker π = ` a subset of the image of `ψ` by steps 5 and 6; multiplying back, `a` is in the image.

## Why the hypothesis is needed

Lifting `φ` to *some* continuous `ψ` is the weak form of the problem, and for `Q^ab` the weak form holds without any conjecture. What is produced here is a solution whose image is all of `A`, and that is a strictly stronger demand: the procyclic group `Ẑ`, which is free profinite of rank one and therefore satisfies the weak form verbatim, admits no surjection onto `S₃`, so it fails the surjective form for the embedding problem `S₃ ↠ Z/2`. The step that rules this out here is step 2, where freeness on a set `X` together with non-finite-generation forces `X` to be infinite, and then step 4, which spends infinitely many free generators to cover `ker π`. The uniqueness half of freeness is used in step 7: without it, nothing ties the constructed `ψ` back to the given `φ`, only to its values on the generators.

Hypothesis-free proofs of projectivity give weak solutions and no control over the image; proper solvability for all finite embedding problems is, for groups of countable rank, of the same strength as freeness itself, so it cannot be extracted from the known projectivity statement.

```lean
/-- A homomorphism into a group regarded as discrete is continuous exactly when the
preimage of every point is open. -/
def IsLocallyConstantHom {G H : Type} [Group G] [TopologicalSpace G] [Group H]
    (φ : G →* H) : Prop :=
  ∀ h : H, IsOpen ((φ : G → H) ⁻¹' {h})

/-- A topological group is topologically finitely generated if some finite subset
generates a dense subgroup. -/
def TopFinGen (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∃ S : Set G, S.Finite ∧
    closure ((Subgroup.closure S : Subgroup G) : Set G) = Set.univ

/-- Proper solvability of finite embedding problems over `ℚ^ab`: assuming the absolute
Galois group of `ℚ^ab` is not topologically finitely generated, for every surjection
`π : A → B` of finite groups and every continuous surjection `φ` onto `B` there is a
*surjective* continuous `ψ` onto `A` with `π ∘ ψ = φ`. -/
def Result : Prop :=
  ¬ TopFinGen GalQAb →
    ∀ (A B : Type) [Group A] [Group B] [Finite A] [Finite B] (π : A →* B),
      Function.Surjective π →
        ∀ φ : GalQAb →* B, IsLocallyConstantHom φ → Function.Surjective φ →
          ∃ ψ : GalQAb →* A, IsLocallyConstantHom ψ ∧ Function.Surjective ψ ∧
            π.comp ψ = φ
```

## Check report (separate AI call)
Lean did not accept a proof:
Proof.lean failed (line numbers include a 6-7 line header):
Proof.lean:43:4: warning: Try this: 
  haveI̵

The goal is a proposition, so `have` is preferred over `haveI`.
The difference between `have` and `haveI` is that `haveI` inlines the value.
But this is not relevant for proofs because of proof irrelevance.

Note: This linter can be disabled with `set_option linter.style.haveILetI false`
Proof.lean:40:2: warning: Try this: 
  haveI̵

The goal is a proposition, so `have` is preferred over `haveI`.
The difference between `have` and `haveI` is that `haveI` inlines the value.
But this is not relevant for proofs because of proof irrelevance.

Note: This linter can be disabled with `set_option linter.style.haveILetI false`
Proof.lean:71:4: error: Type mismatch: After simplification, term
  (kemb c).property
 has type
  True
but is expected to have type
  φ (ι ↑(kemb c)) = 1
Proof.lean:82:17: warning: `if_pos` has been deprecated: Use `ite_eq_left` instead

Hint: Replace the deprecated name:
  i̵f̵_̵p̵o̵s̵i̲t̲e̲_̲e̲q̲_̲l̲e̲f̲t̲
Proof.lean:84:17: warning: `if_neg` has been deprecated: Use `ite_eq_right` instead

Hint: Replace the deprecated name:
  i̵f̵_̵n̵e̵g̵i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲
Proof.lean:87:12: warning: `dif_pos` has been deprecated: Use `dite_eq_left` instead

Hint: Replace the deprecated name:
  d̵i̵f̵_̵p̵o̵s̵d̲i̲t̲e̲_̲e̲q̲_̲l̲e̲f̲t̲
Proof.lean:91:12: warning: `dif_neg` has been deprecated: Use `dite_eq_right` instead

Hint: Replace the deprecated name:
  d̵i̵f̵_̵n̵e̵g̵d̲i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲
Proof.lean:96:15: warning: `if_neg` has been deprecated: Use `ite_eq_right` instead

Hint: Replace the deprecated name:
  i̵f̵_̵n̵e̵g̵i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲
Proof.lean:96:26: warning: `dif_pos` has been deprecated: Use `dite_eq_left` instead

Hint: Replace the deprecated name:
  d̵i̵f̵_̵p̵o̵s̵d̲i̲t̲e̲_̲e̲q̲_̲l̲e̲f̲t̲
Proof.lean:110:15: warning: `if_neg` has been deprecated: Use `ite_eq_right` instead

Hint: Replace the deprecated name:
  i̵f̵_̵n̵e̵g̵i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲
Proof.lean:110:27: warning: `dif_neg` has been deprecated: Use `dite_eq_right` instead

Hint: Replace the deprecated name:
  d̵i̵f̵_̵n̵e̵g̵d̲i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲
Proof.lean:140:2: warning: Try this: 
  haveI̵

The goal is a proposition, so `have` is preferred over `haveI`.
The difference between `have` and `haveI` is that `haveI` inlines the value.
But this is not relevant for proofs because of proof irrelevance.

Note: This linter can be disabled with `set_option linter.style.haveILetI false`
Proof.lean:141:2: warning: Try this: 
  haveI̵

The goal is a proposition, so `have` is preferred over `haveI`.
The difference between `have` and `haveI` is that `haveI` inlines the value.
But this is not relevant for proofs because of proof irrelevance.

Note: This linter can be disabled with `set_option linter.style.haveILetI false`
Proof.lean:142:2: warning: Try this: 
  haveI̵

The goal is a proposition, so `have` is preferred over `haveI`.
The difference between `have` and `haveI` is that `haveI` inlines the value.
But this is not relevant for proofs because of proof irrelevance.

Note: This linter can be disabled with `set_option linter.style.haveILetI false`
Proof.lean:143:2: warning: Try this: 
  haveI̵

The goal is a proposition, so `have` is preferred over `haveI`.
The difference between `have` and `haveI` is that `haveI` inlines the value.
But this is not relevant for proofs because of proof irrelevance.

Note: This linter can be disabled with `set_option linter.style.haveILetI false`
Proof.lean:144:8: error: synthesized type class instance is not definitionally equal to expression inferred by typing rules, synthesized
  this✝²
inferred
  iA

