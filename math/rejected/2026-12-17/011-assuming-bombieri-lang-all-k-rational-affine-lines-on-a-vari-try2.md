# Assuming Bombieri-Lang, all K-rational affine lines on a variety of general type lie in one proper closed subset

- Hypothesis: #11 Bombieri-Lang conjecture ([file](../../hypotheses/011-bombieri-lang-conjecture.md), [Lean](../../formal/H011.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [011-assuming-bombieri-lang-all-k-rational-affine-lines-on-a-vari-try2.lean](011-assuming-bombieri-lang-all-k-rational-affine-lines-on-a-vari-try2.lean)

## Result
Let K be a number field and X a smooth, proper, integral K-scheme of general type with positive dimension. Then X has one proper Zariski-closed subset Z with this property: for every K-morphism g from the affine line 𝔸¹_K = Spec K[t] to X, the image g(𝔸¹_K) lies inside Z. So Z contains every K-rational line in X, including degenerate lines that are constant maps.

## How it follows from the hypothesis
1. Let Z be the Zariski closure of X(K), the set of K-rational points. Z is closed. Bombieri-Lang says X(K) is not dense, so Z ≠ X.
2. A polynomial that vanishes at every point of an infinite field is zero. A number field has characteristic 0, so it is infinite. So every nonzero p ∈ K[t] has some a ∈ K with p(a) ≠ 0.
3. For each a ∈ K, the evaluation map K[t] → K, t ↦ a, gives a section s_a : Spec K → 𝔸¹_K of the structure map. It is a section because evaluation composed with the constant inclusion K → K[t] is the identity, and Spec is functorial. The image of s_a is the prime (t − a), so s_a is a K-rational point of 𝔸¹_K.
4. The rational points of 𝔸¹_K are Zariski dense. Any nonempty open set contains a nonempty basic open D(p) with p ≠ 0. By step 2 some a has p(a) ≠ 0. Then the prime ker(eval_a) does not contain p, so the point s_a lies in D(p).
5. Let g : 𝔸¹_K → X be a K-morphism, so g ≫ f is the structure map. If s is a section of 𝔸¹_K, then s ≫ g is a section of X. So g sends 𝔸¹_K(K) into X(K).
6. g is continuous. So g(𝔸¹_K) = g(closure of 𝔸¹_K(K)) ⊆ closure(g(𝔸¹_K(K))) ⊆ closure(X(K)) = Z.

## Why the hypothesis is needed
The proper closed set Z comes only from step 1, and Bombieri-Lang is what supplies it. The Result also implies the density part of the conjecture. Composing 𝔸¹_K → Spec K with a rational point gives a constant line, so every rational point lies in Z. So proving the Result without the hypothesis would settle Bombieri-Lang for all varieties of general type, which is open. The Result also says something geometric of its own: one fixed exceptional set contains every K-rational line on X, whatever its degree.

```lean
open AlgebraicGeometry CategoryTheory

/-- The structure morphism of the affine line `Spec K[t] → Spec K`. -/
def lineStructure (K : Type) [Field K] :
    Spec (CommRingCat.of (Polynomial K)) ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K))

/-- On a positive dimensional smooth proper variety of general type over a number field there is
a single proper Zariski-closed subset containing the image of every `K`-morphism from the
affine line. -/
def Result : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of K)),
    AlgebraicGeometry.Smooth f → AlgebraicGeometry.IsProper f → IsGeneralType f →
      ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧
        ∀ g : Spec (CommRingCat.of (Polynomial K)) ⟶ X, g ≫ f = lineStructure K →
          ∀ t : Spec (CommRingCat.of (Polynomial K)), g t ∈ Z
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English description matches the Lean `Result`. Both say there is one closed set Z ≠ X that contains the image of every K-morphism 𝔸¹_K → X, and both include constant maps. "Positive dimension" is already built into `HasMaximalKodairaDim` (the condition 0 < d).
- **Restatement, not new content.** The Result is equivalent to the hypothesis. The write-up itself admits this: a constant map 𝔸¹_K → Spec K → X has a K-rational point as its image. So the Result implies that X(K) lies inside a proper closed set Z. That is exactly the claim that X(K) is not dense.
- **The other direction is routine.** Take Z to be the closure of X(K). The K-points of 𝔸¹ are dense, and g is continuous, so g(𝔸¹_K) lies in Z. Bombieri-Lang is used only to say Z ≠ X. Nothing about lines, rational curves or geometry is involved.
- **The "new" part about lines adds nothing.** Rational curves defined over K have dense K-points, so they automatically lie in the closure of X(K). This is the standard observation that points on rational curves belong to Lang's exceptional set.
- **The real geometric version is a different statement.** Lang's exceptional-set conjecture puts nonconstant curves defined over K̄ (rational curves and images of abelian varieties) inside one proper closed set. This Result only handles curves defined over K, and only by taking the closure of the rational points.
- **Verdict: not worth keeping.** It is the hypothesis rewritten, with a trivial topological step added.
- **Side note.** A 2026 preprint mentions that Alpöge announced a proof of Vojta's conjecture, which would include Bombieri-Lang. I only found it mentioned secondhand and have not checked it. It does not change the verdict.
- **Searches.** One search: "Bombieri-Lang conjecture rational curves defined over K contained in Zariski closure of rational points exceptional set".

Sources:
- [Bombieri–Lang conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Bombieri%E2%80%93Lang_conjecture)
- [Invitation to Integral and Rational points on curves and surfaces](https://arxiv.org/pdf/1407.7750)
- [Geometry and arithmetic of primary Burniat surfaces](https://arxiv.org/pdf/1502.07329)
- [Recent progress on the geometric Bombieri–Lang conjecture](https://arxiv.org/pdf/2607.02165)
- [On Serre's uniformity question and the Bombieri-Lang conjecture](https://arxiv.org/pdf/2612.13015)
- [Clustered families and applications to Lang-type conjectures](https://arxiv.org/pdf/2010.11301)
