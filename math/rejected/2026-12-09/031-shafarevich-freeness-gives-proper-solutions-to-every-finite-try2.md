# Shafarevich freeness gives proper solutions to every finite embedding problem over Q^ab

- Hypothesis: #31 Shafarevich freeness conjecture ([file](../../hypotheses/031-shafarevich-freeness-conjecture.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [031-shafarevich-freeness-gives-proper-solutions-to-every-finite-try2.lean](031-shafarevich-freeness-gives-proper-solutions-to-every-finite-try2.lean)

## Result
Write G = Gal(Q̄/Q^ab) with its Krull topology. Suppose some finite group K receives infinitely many continuous homomorphisms from G. This is a known arithmetic fact: for example, the Kummer extensions Q^ab(p^{1/3}) give infinitely many continuous maps G → Z/3. Then every finite embedding problem for G has a proper solution. Concretely, take any surjection α : B ↠ A of finite groups and any continuous surjection φ : G ↠ A. Then there is a continuous **surjection** ψ : G ↠ B with α ∘ ψ = φ.

In field terms: if L/Q^ab is a finite Galois extension with group A and B ↠ A is any finite group extension, then L embeds in a Galois extension M/Q^ab with Gal(M/Q^ab) ≅ B, compatibly with the given map to A.

## How it follows from the hypothesis
1. Freeness supplies generators ι : X → G that converge to 1, together with the unique-extension property for finite targets.
2. Suppose X were finite. Then a continuous homomorphism χ : G → K is determined by χ ∘ ι, so χ ↦ χ ∘ ι injects the continuous homomorphisms into the finite set X → K. This contradicts the assumption on K, so X is infinite (`infinite_of_free`).
3. ker φ is an open subgroup, so the set S of x with ι x ∉ ker φ is finite. The complement of S is therefore infinite.
4. Inject the finite group ker α into the complement of S by a map d.
5. Define f : X → B as follows. On d(m), f takes the value m. Elsewhere, f(x) = 1 when φ(ι x) = 1, and otherwise f(x) is a chosen preimage of φ(ι x) under α. Then f is 1 outside the finite set S ∪ range d, and α(f x) = φ(ι x) for every x.
6. The universal property gives a continuous ψ : G → B with ψ ∘ ι = f.
7. The map α ∘ ψ is continuous and agrees with φ on the generators. By uniqueness in the universal property (applied to the target A), α ∘ ψ = φ.
8. ψ is surjective. Given b, pick g with φ(g) = α(b). Then c = ψ(g)⁻¹b lies in ker α, so ψ(g · ι(d c)) = ψ(g)c = b.

## Why the hypothesis is needed
Without the hypothesis, the statement is open. Take A trivial: it then says every finite group B is a continuous quotient of Gal(Q̄/Q^ab), which is the inverse Galois problem over Q^ab. That problem is open. The unconditional facts are much weaker:
- Gal(Q̄/Q^ab) is projective (cohomological dimension 1), which gives only *weak* solutions, where ψ need not be onto.
- Iwasawa's theorem handles only the prosolvable quotient, so it covers only solvable B.

Turning weak solutions into proper ones for non-solvable kernels is exactly what freeness provides. The proof uses the generators converging to 1, infinitely many of them in ker φ, to carry the whole kernel of α. The extra assumption about K is known and only rules out the degenerate finite-rank reading of freeness. Iwasawa's criterion shows that proper solvability of all finite embedding problems, together with countable rank, characterises the free group of countable rank. So this Result carries essentially the full content of the conjecture rather than a known consequence of it.

```lean
/-- A homomorphism from `GalQAb` to a (discrete) group is continuous. -/
def IsContHom {A : Type} [Group A] (φ : GalQAb →* A) : Prop :=
  ∀ a : A, IsOpen ((φ : GalQAb → A) ⁻¹' {a})

/-- If some finite group receives infinitely many continuous homomorphisms from
`Gal(Q̄/Q^ab)`, then every finite embedding problem for `Gal(Q̄/Q^ab)` has a proper
(surjective) continuous solution. -/
def Result : Prop :=
  ∀ (K : Type) [Group K] [Finite K],
    Set.Infinite {χ : GalQAb →* K | IsContHom χ} →
    ∀ (A B : Type) [Group A] [Group B] [Finite A] [Finite B] (α : B →* A),
      Function.Surjective α →
      ∀ φ : GalQAb →* A, IsContHom φ → Function.Surjective φ →
        ∃ ψ : GalQAb →* B, IsContHom ψ ∧ Function.Surjective ψ ∧ α.comp ψ = φ
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English text claims what Result says and nothing more. Result takes as a hypothesis that some finite K receives infinitely many continuous maps from G. It concludes that whenever α : B ↠ A is a surjection of finite groups and φ : G ↠ A is a continuous surjection, there is a continuous surjection ψ : G ↠ B with α∘ψ = φ. The English states the same thing. The Kummer remark is true and is only commentary: it does not add anything to what is claimed.
- **FROM_WILD.** The proof does use freeness in a real way. But the Result is a textbook consequence of the conjecture and, given known facts, equivalent to it. It is not a new consequence.
  - Free profinite groups of infinite rank have every finite embedding problem properly solvable. This is standard (Fried–Jarden, *Field Arithmetic*; Melnikov; Chatzidakis). Steps 1–8 are the usual proof of it.
  - Iwasawa's criterion: a profinite group of countable rank is free if and only if every finite embedding problem for it has a proper solution.
  - G = Gal(Q̄/Q^ab) has countable rank, and the K-hypothesis is known to hold. So Result is equivalent to the Shafarevich conjecture. The submission's own last paragraph says this.
  - Harbater's notes and the Encyclopedia of Mathematics both present the conjecture in this embedding-problem form. So the Result is a standard restatement (one direction of a known equivalence), not something new derived from the wild hypothesis.
  - Under the rule that restatements and known consequences count as NO, the answer is NO.
- **Formalisation is acceptable.** The Lean definition of free profinite group, with generators converging to 1 and a unique continuous extension to finite discrete targets, is a fair model.
- **Search.** I ran one search: "Shafarevich conjecture Q^ab free profinite equivalent every finite embedding problem solvable Iwasawa criterion". It found:
  - Harbater's notes, which state Iwasawa's criterion and the conjecture in exactly this form: https://www2.math.upenn.edu/~harbater/sc1.pdf
  - The Encyclopedia of Mathematics entry on the Shafarevich conjecture, which also covers projectivity (weak solutions only) and the solvable case due to Iwasawa: https://encyclopediaofmath.org/wiki/Shafarevich_conjecture
  - Harbater on free Galois groups: https://www2.math.upenn.edu/~harbater/freegal.pdf
  - Jarden: https://www.tau.ac.il/~jarden/Articles/paper61.pdf
- **Verdict:** not worth keeping. This is a known equivalent reformulation of the conjecture.
