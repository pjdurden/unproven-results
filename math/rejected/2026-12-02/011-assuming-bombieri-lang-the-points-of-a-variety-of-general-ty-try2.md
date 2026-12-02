# Assuming Bombieri-Lang, the points of a variety of general type whose residue field embeds into K are not Zariski dense

- Hypothesis: #11 Bombieri-Lang conjecture ([file](../../hypotheses/011-bombieri-lang-conjecture.md), [Lean](../../formal/H011.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [011-assuming-bombieri-lang-the-points-of-a-variety-of-general-ty-try2.lean](011-assuming-bombieri-lang-the-points-of-a-variety-of-general-ty-try2.lean)

## Result
Let K be a number field and X a smooth proper integral K-scheme of general type. Consider the set of all points x of X whose residue field κ(x) has some ring homomorphism into K. This set is not Zariski dense.

The embedding κ(x) → K can be any ring homomorphism. It does not have to fix K, and it does not have to be compatible with the structure map of X over Spec K. So the set can contain points that only become K-points after a Galois conjugation of K. It can also contain points whose residue field is some other field that sits inside K. In particular, the morphisms Spec K → X all land in a proper closed subset, even those that are not required to lie over the base.

## How it follows from the hypothesis
1. Take a point x and a ring map φ : κ(x) → K. Compose Spec(φ) with the canonical morphism Spec κ(x) → X. This gives a scheme morphism t : Spec K → X whose image is x. In general t is not a K-point, because t ≫ f can be a nontrivial endomorphism of Spec K.
2. Spec is fully faithful, so t ≫ f = Spec(ψ) for a unique ring endomorphism ψ of K.
3. ψ is injective because K is a field. It is also ℚ-linear, and K has finite dimension over ℚ, so ψ is surjective. Therefore ψ is an automorphism e of K.
4. Precompose with the automorphism of Spec K given by e⁻¹ and set s = Spec(e⁻¹) ≫ t. Then s ≫ f = Spec(e⁻¹) ≫ Spec(ψ) = Spec(ψ ≫ e⁻¹) = id. So s is a genuine K-rational point.
5. Spec K has only one point, the zero ideal, and s sends it to x. So x is in rationalPoints f.
6. So the set in the Result is contained in the set of K-rational points. If it were dense, the larger set would be dense too, which contradicts Bombieri-Lang.

## Why the hypothesis is needed
The Result includes the Bombieri-Lang conclusion, because every K-rational point x has κ(x) ≅ K. Without the conjecture there is no known reason why the K-points of an arbitrary smooth proper variety of general type over a number field should fail to be dense, so the Result could not be proved. The proof adds one reduction: any embedding of residue fields can be untwisted into a section of f, because every endomorphism of a number field is an automorphism.

Limitations:
- The Result is equivalent to Bombieri-Lang and follows from it in a few lines. It is a strengthened reformulation, not a deep new consequence.
- The fact that Galois conjugation can be undone is standard.

```lean
open AlgebraicGeometry CategoryTheory

/-- On a smooth proper variety of general type over a number field `K`, the points whose
residue field admits some ring embedding into `K` (no compatibility with the structure map
required) are not Zariski dense. -/
def Result : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of K)),
    AlgebraicGeometry.Smooth f → AlgebraicGeometry.IsProper f → IsGeneralType f →
      ¬ Dense {x : X | Nonempty (X.residueField x →+* K)}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement matches `Result`: Spec K → X with K a number field, smooth, proper, integral, of general type (as defined in the Lean file), and the set {x | there is a ring map κ(x) →+* K} is not dense. The English does not overstate it. It also says, correctly, that the embedding does not need to respect the structure map.
- **From the wild part: no, because this is a restatement.** The authors' own "Limitations" section says `Result` is equivalent to Bombieri–Lang. The extra content is a standard fact: any ring endomorphism of a number field is an automorphism, because it is injective, ℚ-linear and K is finite over ℚ. That lets a Galois-twisted point Spec K → X be untwisted into a section of f. So the set in `Result` equals the set of K-rational points. The reverse direction holds too, since every K-rational point has κ(x) ≅ K. Bombieri–Lang is used once, to finish the proof, so this is the conjecture repackaged. It is not a consequence of the wild part.
- **Novelty.** Nothing in the literature states this exact formulation, but it is folklore. Galois conjugates of K-rational points are again K-rational points, and Aut(K) acts on X(K) when X is defined over K. Weak Bombieri–Lang is the standard statement, given in the Wikipedia article and in Bresciani's paper on fields finitely generated over ℚ. One standard search: "Bombieri-Lang conjecture rational points Galois conjugate residue field embeds into K not Zariski dense". It found nothing beyond the standard statements. The result is trivially equivalent to the hypothesis.
- **Verdict.** Not worth keeping. It is a tautological reformulation of Bombieri–Lang with one standard lemma about number fields.

Sources:
- [Bombieri–Lang conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Bombieri%E2%80%93Lang_conjecture)
- [Bresciani, arXiv:2012.15765](https://www.arxiv.org/abs/2012.15765)
- [Recent progress on the geometric Bombieri–Lang conjecture, arXiv:2607.02165](https://arxiv.org/pdf/2607.02165)
