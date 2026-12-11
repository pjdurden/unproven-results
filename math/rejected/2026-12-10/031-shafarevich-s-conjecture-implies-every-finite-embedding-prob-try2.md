# Shafarevich's conjecture implies every finite embedding problem over Q^ab has a proper solution

- Hypothesis: #31 Shafarevich freeness conjecture ([file](../../hypotheses/031-shafarevich-freeness-conjecture.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [031-shafarevich-s-conjecture-implies-every-finite-embedding-prob-try2.lean](031-shafarevich-s-conjecture-implies-every-finite-embedding-prob-try2.lean)

## Result
Let G be the absolute Galois group of Q^ab with its Krull topology. Suppose G is not topologically finitely generated. This premise is a known fact, since Q^ab has infinitely many independent quadratic extensions by Kummer theory. Then every finite embedding problem for G has a proper solution.

Concretely, take a finite Galois extension L/Q^ab with group H. Take any finite group H' with a surjection π : H' → H. Then L sits inside a Galois extension M/Q^ab with Gal(M/Q^ab) ≅ H', and restriction from M to L corresponds to π. In the Lean statement: for every continuous surjection φ : G → H and every surjection π : H' → H of finite groups, there is a continuous surjection ψ : G → H' with π ∘ ψ = φ.

This is the strong, proper form of the embedding property. The weak form (some lift exists, not necessarily onto) is known unconditionally because cd(Q^ab) ≤ 1. The proper form for Q^ab is open. By Iwasawa's criterion it is equivalent to the conjecture itself, because G has countable rank. It also implies the consequence listed above (realize every H' with H trivial), but it is much stronger: every Galois extension of Q^ab extends along every group extension of its Galois group.

## How it follows from the hypothesis
1. Freeness gives a basis ι : X → G that converges to 1, generates G topologically, and has the universal property for finite groups. If X were finite, the finite set ι(X) would generate G topologically, which contradicts the premise. So X is infinite.
2. φ is continuous, so ker φ is open. By convergence to 1, the set B = {x : φ(ι x) ≠ 1} is finite. So the complement of B is infinite, and we can choose an injection g : H' → X whose image lies outside B.
3. Choose a set-theoretic section s of π. Define f : X → H' as follows. On g(k), f takes the value k if π k = 1, and 1 otherwise. On every other x, f takes the value s(φ(ι x)), or 1 when φ(ι x) = 1. Then f has finite support (it lies in range g ∪ B), and π(f x) = φ(ι x) for every x.
4. The universal property gives a continuous ψ : G → H' with ψ(ι x) = f x.
5. π ∘ ψ is continuous, because each fibre is a finite union of fibres of ψ. It agrees with φ on the basis. The uniqueness clause of freeness, applied to H, gives π ∘ ψ = φ.
6. ψ is surjective. Given k' in H', pick σ with φ σ = π k'. Then κ = k'·ψ(σ)⁻¹ lies in ker π, and ψ(ι(g κ)) = κ. So ψ(ι(g κ)·σ) = k'.

## Why the hypothesis is needed
Unconditionally, all that is known about Q^ab in this direction is projectivity (weak solutions) and partial results for special classes of embedding problems. Proper solvability of all finite embedding problems over Q^ab is open. Since G is countably generated and not finitely generated, Iwasawa's criterion shows it is equivalent to Shafarevich's conjecture. The proof above uses freeness in an essential way. It needs an infinite basis tending to 1, so that unused basis elements can be sent onto the kernel of π, and it needs the uniqueness clause to force π ∘ ψ = φ. Projectivity alone cannot make the lift surjective.

```lean
/-- `G` is topologically finitely generated. -/
def TopFinGen (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∃ S : Set G, S.Finite ∧ closure ((Subgroup.closure S : Subgroup G) : Set G) = Set.univ

/-- Every finite embedding problem for `G` has a proper (surjective) solution. -/
def EmbeddingProblemsProperlySolvable (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∀ (H H' : Type) [Group H] [Finite H] [Group H'] [Finite H'] (π : H' →* H),
    Function.Surjective π →
    ∀ φ : G →* H, (∀ h : H, IsOpen ((φ : G → H) ⁻¹' {h})) → Function.Surjective φ →
      ∃ ψ : G →* H', (∀ h : H', IsOpen ((ψ : G → H') ⁻¹' {h})) ∧
        Function.Surjective ψ ∧ π.comp ψ = φ

def Result : Prop :=
  ¬ TopFinGen GalQAb → EmbeddingProblemsProperlySolvable GalQAb
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim matches the Lean `Result`. Both say: if Gal(Q̄/Q^ab) is not topologically finitely generated, then every finite embedding problem for it has a proper (onto) solution, with continuity expressed through open fibres. The extra commentary in the English text does not widen the claim.
- **From the wild part.** The proof does use the full freeness hypothesis: an infinite basis tending to 1, the universal property, and the uniqueness clause. But the Result is a restatement of the hypothesis, not a real consequence of it.
  - The premise ¬TopFinGen is already known to hold for G_{Q^ab}. So the Result amounts to "every finite embedding problem for G_{Q^ab} has a proper solution."
  - G_{Q^ab} has countable rank. By Iwasawa's criterion, a profinite group of countable rank is free exactly when every finite embedding problem for it has a proper solution. So the Result is equivalent to Shafarevich's conjecture, and the English write-up says so itself.
  - The implication "free of infinite rank ⇒ all finite embedding problems properly solvable" is standard textbook material (Fried–Jarden, *Field Arithmetic*, the chapter on free profinite groups). The Lean proof reproduces the usual argument: move the unused basis elements onto the kernel of π.
  - Net effect: the hypothesis is just recast in embedding-problem language. Nothing new follows from the wild assumption.
- **Novelty.** Both the equivalence and the formulation of the conjecture are known. Harbater's notes state the conjecture for G_{Q^ab} and relate it to embedding problems. Iwasawa proved the solvable-kernel case. The Haran–Jarden / Harbater–Stevenson literature states Iwasawa's criterion.
- **Verdict:** not worth keeping. It is a known equivalent reformulation of the hypothesis.

Sources:
- [Harbater, notes on the Shafarevich Conjecture](https://www2.math.upenn.edu/~harbater/sc1.pdf)
- [Harbater–Stevenson, semi-free profinite groups](https://www2.math.upenn.edu/~harbater/semifree.pdf)
- [Haran, freeness criteria](https://www.tau.ac.il/~haran/Papers/freer.pdf)
- [Jarden, paper 61](https://www.tau.ac.il/~jarden/Articles/paper61.pdf)
- [Jarden, paper 99](https://www.tau.ac.il/~jarden/Articles/paper99.pdf)
- [arXiv 0810.0845](https://arxiv.org/pdf/0810.0845.pdf)
- [Wikipedia: Absolute Galois group](https://en.wikipedia.org/wiki/Absolute_Galois_group)
