# If Shafarevich's conjecture holds, every finite embedding problem over ℚ^ab has a weak solution

- Hypothesis: #31 Shafarevich freeness conjecture ([file](../../hypotheses/031-shafarevich-freeness-conjecture.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [031-if-shafarevich-s-conjecture-holds-every-finite-embedding-pro-try1.lean](031-if-shafarevich-s-conjecture-holds-every-finite-embedding-pro-try1.lean)

## Result
Write G = Gal(ℚ̄/ℚ^ab) with its Krull topology. Take finite groups E and H, a surjection π : E → H, and a continuous homomorphism φ : G → H. Then φ lifts through π: some continuous homomorphism ψ : G → E satisfies π ∘ ψ = φ.

In Galois terms: suppose L/ℚ^ab is a finite Galois extension with group embedded in H, and E is any finite group extension of H. Then L sits inside a Galois extension M/ℚ^ab whose group maps to E compatibly with the projection to H. So G is a projective profinite group.

## How it follows from the hypothesis
1. Unpack freeness. G has a generating family ι : X → G that converges to 1. Also, every finitely supported map from X into a finite group extends to exactly one continuous homomorphism.
2. The kernel of φ is open, because it is the preimage of {1}. Since ι converges to 1, only finitely many x satisfy φ(ι x) ≠ 1.
3. Pick a section of π that sends 1 to 1. Define f(x) as the chosen preimage of φ(ι x). Then f has finite support.
4. By the existence part of freeness, f extends to a continuous homomorphism ψ : G → E.
5. The preimage under ψ of any set is a union of fibres of ψ, so it is open. In particular π ∘ ψ is continuous.
6. Both π ∘ ψ and φ are continuous homomorphisms that agree with x ↦ φ(ι x) on the generators. By the uniqueness part of freeness, π ∘ ψ = φ.

## Why the hypothesis is needed
Without the hypothesis, the result says that Gal(ℚ̄/ℚ^ab) is projective, which is the same as having cohomological dimension at most 1. That is a deep arithmetic statement about ℚ^ab, and nothing in Mathlib reaches it. The proof here does not use any arithmetic of ℚ^ab. It uses only two features of a free profinite group: the finitely supported lifting property (existence) and the rigidity that a homomorphism is determined by its values on the generators (uniqueness). Both come from the hypothesis.

```lean
/-- A homomorphism into a finite discrete group is continuous iff all fibres are open. -/
def FibresOpen {G K : Type} [Group G] [TopologicalSpace G] [Group K] (φ : G →* K) : Prop :=
  ∀ k : K, IsOpen ((φ : G → K) ⁻¹' {k})

/-- Every finite embedding problem for the absolute Galois group of `ℚ^ab` is weakly solvable,
i.e. this group is projective. -/
def Result : Prop :=
  ∀ (H E : Type) [Group H] [Finite H] [Group E] [Finite E] (π : E →* H),
    Function.Surjective π → ∀ φ : GalQAb →* H, FibresOpen φ →
      ∃ ψ : GalQAb →* E, FibresOpen ψ ∧ π.comp ψ = φ
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement says the same thing as the Lean `Result`. `FibresOpen` on a map into a finite discrete group is exactly continuity. "Weakly solvable" correctly means ψ need not be surjective, and the Lean does not require surjectivity. The "Galois terms" paragraph is a bit loose ("group embedded in H"), but it adds nothing beyond `Result`.
- **From wild: NO, for two reasons.**
  1. **The step from the hypothesis is textbook.** Free profinite groups are projective. This is a standard lemma (Fried–Jarden, *Field Arithmetic*, ch. 22; Ribes–Zalesskii). The proof given is the standard one: lift the generators through a section of π, then use uniqueness. It uses only the formal universal property of freeness and none of the arithmetic of ℚ^ab, so the hypothesis serves as an abstract wrapper.
  2. **The conclusion is already known without the hypothesis.** It is classical that Gal(ℚ̄/ℚ^ab) has cohomological dimension ≤ 1, which means it is projective. This follows from Serre, *Galois Cohomology* II.3.3, applied to ℚ^ab: it is totally imaginary, and for every prime p it has infinite p-power degree, both globally and locally. Projectivity is the "easy half" of Shafarevich's conjecture. The open part is solving every finite embedding problem *properly* (with a surjective lift), which Iwasawa's criterion requires. The result here never touches that part. **Caveat:** my search did not find a source stating cd(ℚ^ab) ≤ 1 explicitly; this point comes from my recall of Serre's proposition. Even without it, reason 1 alone gives NO.
- **Novelty: KNOWN.** "Free ⇒ projective" is in the standard textbooks, and the unconditional result appears in the cohomological-dimension literature (see Haran's notes below). Search: "Gal(Qbar/Q^ab) projective cohomological dimension 1 Serre". Relevant sources: [Haran, cohomological dimension notes](https://www.tau.ac.il/~haran/Papers/cohdim.pdf), [Haran, Serre's theorem](https://tau.ac.il/~haran/Papers/serres_thm.pdf), [Harbater, free Galois groups](https://www2.math.upenn.edu/~harbater/freegal.pdf), [arXiv 2308.00903](https://arxiv.org/pdf/2308.00903), [arXiv math/0511211](https://arxiv.org/pdf/math/0511211), [Wikipedia: Cohomological dimension](https://Www.wikipedia.org/wiki/Cohomological_dimension).
- **Verdict:** Not worth keeping. It specialises a textbook lemma to a known projective group.
