# Shafarevich's conjecture implies that Gal(Q̄/Q^ab) is topologically finitely generated or solves every finite embedding problem

- Hypothesis: #31 Shafarevich freeness conjecture ([file](../../hypotheses/031-shafarevich-freeness-conjecture.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [031-shafarevich-s-conjecture-implies-that-gal-q-q-ab-is-topologi-try2.lean](031-shafarevich-s-conjecture-implies-that-gal-q-q-ab-is-topologi-try2.lean)

## Result

Write G = Gal(Q̄/Q^ab). Assuming the hypothesis, at least one of the following holds:

1. **G is topologically finitely generated.**
2. **Every finite embedding problem for G has a proper solution.** Take any finite group A, any continuous surjection φ : G → A, and any surjection of finite groups α : B → A. Then there is a continuous *surjection* ψ : G → B with α ∘ ψ = φ.

In field terms, the second option says this. Let L/Q^ab be a finite Galois extension with group A, and let B → A be any finite group extension of A. Then L sits inside a Galois extension M/Q^ab with Gal(M/Q^ab) ≅ B, and restriction from M to L corresponds to the given map B → A.

## How it follows from the hypothesis

1. Unpack the hypothesis. It gives a set X and a map ι : X → G with three properties:
   - every open subgroup contains ι x for all but finitely many x;
   - the image of ι topologically generates G;
   - any finitely supported map X → H into a finite group H extends to exactly one continuous homomorphism G → H.
2. **If X is finite:** the finite set ι(X) topologically generates G. That is option 1.
3. **If X is infinite,** fix φ and α as in option 2:
   - The kernel of φ is the preimage of {1}, so it is open.
   - By the convergence property, the set S = {x : φ(ι x) ≠ 1} is finite.
   - So the complement of S is infinite. This gives an injection e from the finite group ker α into X \ S.
4. Pick a section s : A → B with α ∘ s = id. Define f : X → B by:
   - f(x) = s(φ(ι x)) for x in S;
   - f(e k) = k for k in ker α;
   - f(x) = 1 everywhere else.

   Then f is finitely supported, so freeness gives a continuous ψ : G → B with ψ ∘ ι = f.
5. **α ∘ ψ = φ.**
   - α ∘ ψ is continuous, because every preimage under ψ is a union of open fibres.
   - α ∘ ψ agrees with φ on ι(X). On S, α(s(a)) = a. Off S, both sides are 1, since α kills ker α.
   - The uniqueness clause, applied with target A, then forces α ∘ ψ = φ.
6. **ψ is surjective.** Take b in B, and choose g with φ(g) = α(b). By step 5, k = ψ(g)⁻¹ b lies in ker α. Then ψ(g · ι(e k)) = ψ(g) · k = b.

## Why the hypothesis is needed

The two options say very different things about Q^ab:

- **Option 1 is false.** It is known that the absolute Galois group of Q^ab is not finitely generated. So the conclusion carries no information from option 1, and everything rests on option 2.
- **Option 2 is open.** It is the full embedding problem for Q^ab, for arbitrary (non-solvable) finite groups. Iwasawa's theorem covers only the prosolvable quotient. For profinite groups of countable rank, solving all finite embedding problems is Iwasawa's criterion for freeness. Together with the known facts above, option 2 is therefore as strong as Shafarevich's conjecture itself.

Here is why the proof cannot avoid the hypothesis. Proving the Result outright would require one of two things: a formal proof that Q^ab is not "small" (which only pushes everything into option 2), or a direct proof of option 2. A direct proof of option 2 would settle the conjecture. The derivation uses the free generators, their convergence to 1, and the uniqueness of extensions. Uniqueness is what makes the lifted map compatible with φ.

```lean
/-- A topological group is topologically finitely generated. -/
def IsTopFinGen (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∃ S : Set G, S.Finite ∧ closure ((Subgroup.closure S : Subgroup G) : Set G) = Set.univ

/-- Every finite embedding problem for `G` has a proper (surjective, continuous) solution. -/
def EmbeddingProblemsSolvable (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∀ (A B : Type) [Group A] [Finite A] [Group B] [Finite B] (φ : G →* A) (α : B →* A),
    (∀ a : A, IsOpen ((φ : G → A) ⁻¹' {a})) → Function.Surjective φ →
      Function.Surjective α →
      ∃ ψ : G →* B, (∀ b : B, IsOpen ((ψ : G → B) ⁻¹' {b})) ∧
        Function.Surjective ψ ∧ α.comp ψ = φ

/-- `Gal(ℚ̄/ℚ^ab)` is topologically finitely generated, or it properly solves every finite
embedding problem. -/
def Result : Prop :=
  IsTopFinGen GalQAb ∨ EmbeddingProblemsSolvable GalQAb
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches the Lean `Result` (the two disjuncts, with "continuous" written as open fibres). It does not overstate.
- **Not from the wild part: the Result is just the hypothesis said another way.**
  - The first option, that G = Gal(Q̄/Q^ab) is topologically finitely generated, is known to be false. The submission admits this itself. So the Result reduces to the second option: every finite embedding problem for G has a proper solution (G is "ω-free").
  - Q^ab is countable, so G has countable rank. Iwasawa's criterion (Fried–Jarden, *Field Arithmetic*, Cor. 24.2) says a profinite group of countably infinite rank is free if and only if every finite embedding problem for it has a proper solution. So the second option is equivalent to Shafarevich's conjecture. The submission's own text says this: "option 2 is therefore as strong as Shafarevich's conjecture itself."
  - So, given known mathematics, the Result is equivalent to the Hypothesis. Proving Hypothesis → Result is the easy direction: a free profinite group of infinite rank is ω-free. The disjunction with the first option only hides that the Result is a restatement.
- **Known.** That a free profinite group of infinite rank solves all finite embedding problems is standard textbook material (Fried–Jarden, Ch. 24/25). The equivalence with freeness in countable rank is Iwasawa's criterion, which the search below confirms. Nothing here goes beyond existing theory.
- **Search:** "Iwasawa criterion free profinite group countable rank embedding problems solvable Shafarevich conjecture Q^ab". It confirmed Iwasawa's criterion and the ω-free characterization. It found nothing new about Q^ab.
- **Verdict:** not worth keeping. It is a textbook weakening that is equivalent to the conjecture.

Sources:
- [Jarden, paper61 (tau.ac.il)](https://www.tau.ac.il/~jarden/Articles/paper61.pdf)
- [Jarden, paper99 (tau.ac.il)](https://www.tau.ac.il/~jarden/Articles/paper99.pdf)
- [Permanence criteria for semi-free profinite groups (arXiv 0810.0845)](https://arxiv.org/pdf/0810.0845)
- [Harbater, semi-free groups (upenn)](https://www2.math.upenn.edu/~harbater/semifree.pdf)
- [Embedding problems and open subgroups (arXiv 0912.1164)](https://arxiv.org/pdf/0912.1164)
- [Free subgroups of finitely generated free profinite groups (arXiv 1501.01227)](https://arxiv.org/pdf/1501.01227)
- [Wikipedia: Absolute Galois group](https://en.wikipedia.org/wiki/Absolute_Galois_group)
