# Smooth equivariant maps from a Monster 24-manifold to any real representation, with prescribed values on free orbits

- Hypothesis: #38 Monster manifold ([file](../../hypotheses/038-monster-manifold.md), [Lean](../../formal/H038.lean))
- Date: 2026-11-25
- Status: REJECTED
- Lean: [038-smooth-equivariant-maps-from-a-monster-24-manifold-to-any-re-try1.lean](038-smooth-equivariant-maps-from-a-monster-24-manifold-to-any-re-try1.lean)

## Result
There is a closed connected smooth 24-dimensional string manifold M with A-hat genus 1 and vanishing twisted A-hat genus, carrying a smooth action of the Monster G, such that:

1. There is a dense open set U in M such that each point of U has pairwise distinct translates under G. Its orbit has exactly 2^46 · 3^20 · 5^9 · ... · 59 · 71 points.
2. Let ρ be any linear representation of G on a real normed space V. Let P be any finite set of points on which the action is free and which lie in different orbits, and prescribe any vectors w(p) in V for p in P. Then there is a smooth map Φ: M → V with Φ(gq) = ρ(g)Φ(q) and Φ(p) = w(p) for all p in P.

So, for instance, for each irreducible V the action has smooth equivariant maps from this 24-dimensional shape into V through any chosen vector, although such V may have huge dimension. Faithfulness is not assumed in Result. It is recovered from part 1, and Result implies the hypothesis back (theorem `reverse`).

## How it follows from the hypothesis
1. The orthonormal frame forces the map f to be an immersion, so its derivative in a chart has zero kernel (`imm`).
2. A C^1 map with injective derivative is injective near the point (`locInj`).
3. Fix g in G and let S be the interior of its fixed set. At a limit point p of S, the chart derivatives of f(g^k q) and f(q) agree, by continuity of derivatives.
4. Average f over the powers of g (up to a constant factor, sum over them). The sum is g-invariant and its derivative at p is ord(g) times that of f, hence injective. By step 2, g fixes a neighbourhood of p, so S is closed (`fix_closed`).
5. M is connected and the action is faithful, so S is empty for g ≠ 1. Intersecting the finitely many dense open complements of fixed sets gives the dense open set of points with regular orbits (`free_dense`), and the order of G gives the orbit size.
6. Products of squared distances in the embedding give smooth functions equal to 1 at one point and 0 at finitely many others (`exists_lagr`).
7. Summing u_p(g⁻¹q) ρ(g) w(p) over g and p gives the equivariant interpolating map (`interpolate`).

## Why the hypothesis is needed
Result asserts that a string manifold with these two genera carries a Monster action with regular orbits. Such a manifold is known without the action, and the action is the open part. The theorem `reverse` shows that Result gives back the whole hypothesis, so no proof can avoid the wild content. The faithful smooth action supplies the regular orbits, and the interpolating maps are built from that action and the embedding.

```lean
/-- A closed connected string 24-manifold with the two prescribed genera, on which the Monster
acts smoothly with a dense open set of regular orbits, and such that equivariant smooth maps
to any real representation can be prescribed at finitely many free points of distinct orbits. -/
def Result : Prop :=
  ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace E24 M)
    (_ : IsManifold I24 ((⊤ : ℕ∞) : WithTop ℕ∞) M) (_ : IsManifold I24 1 M)
    (_ : T2Space M) (_ : CompactSpace M) (_ : ConnectedSpace M),
    IsStringManifold M ∧
    (∃ (N : ℕ) (f : M → EuclideanSpace ℝ (Fin N))
      (v : (p : M) → Fin 24 → TangentSpace I24 p),
      ContMDiff I24 (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin N)))
        ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧
      Function.Injective f ∧
      IsOrientedFrame f v ∧
      ahatGenus f v = 1 ∧
      ahatGenusTwisted f v = 0) ∧
    ∃ (G : Type) (_ : Group G) (_ : MulAction G M),
      IsMonster G ∧
      (∀ g : G, ContMDiff I24 I24 ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : M => g • p)) ∧
      (∃ U : Set M, IsOpen U ∧ Dense U ∧ ∀ p ∈ U,
        Function.Injective (fun g : G => g • p) ∧
        Nat.card (MulAction.orbit G p) = monsterOrder) ∧
      ∀ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V)
        (ρ : G →* Module.End ℝ V) (P : Finset M) (w : M → V),
        (∀ p ∈ P, ∀ q ∈ P, ∀ g : G, g • p = q → g = 1) →
        ∃ Φ : M → V,
          ContMDiff I24 (modelWithCornersSelf ℝ V) ((⊤ : ℕ∞) : WithTop ℕ∞) Φ ∧
          (∀ (g : G) (q : M), Φ (g • q) = ρ g (Φ q)) ∧
          ∀ p ∈ P, Φ p = w p
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN

NOTES:

**MATCH**
- The condition `∀ p q ∈ P, g • p = q → g = 1` correctly encodes "free points in distinct orbits".
- Part 1 and the arbitrary real normed V match the Lean, including infinite-dimensional V. "Any vector in V" matches w.
- "Faithfulness is recovered" and "Result implies the hypothesis back" describe the theorem `reverse`. They are true: free points exist because U is dense in a nonempty M.
- "Smooth" means C^∞, as in the Lean.
- The remarks on `reverse` and the instance "each irreducible V" go slightly beyond the literal statement, but they follow immediately. The English section "Why the hypothesis is needed" is commentary and oversells the result.

**FROM_WILD**
- Result copies the hypothesis verbatim: the same M, string condition, genera, embedding, G, `IsMonster` and smooth action. `FaithfulSMul` is replaced by two conclusions that hold for every faithful smooth action of a finite group on a connected closed manifold.
  - (a) The free locus is open and dense. This is the principal orbit theorem for finite groups: a nontrivial finite-order diffeomorphism of a connected manifold cannot fix an open set.
  - (b) Equivariant maps can be prescribed on finitely many free orbits. Take a bump or Lagrange function and sum u(g⁻¹q)ρ(g)w over G.
- Neither (a) nor (b) uses the string condition, Â = 1, Â(M,TM) = 0, dimension 24, simplicity of G, or anything about the Monster beyond its finite order.
  - The wild data is carried through unchanged.
  - The orbit size is just the order of G, read off from the definition of `IsMonster`.
- The same proof gives the same conclusion for, say, Z/2 on a sphere. The implication "faithful ⇒ (a) and (b)" is known mathematics for any finite G.
- The truth of Result does depend on the open existence claim, but only because that claim is restated inside it. `reverse` confirms that Result ⇔ Hypothesis, so it is a restatement with generic standard facts attached. `reverse` is evidence of restatement, not of a genuine consequence.
- Nothing is derived that constrains or exploits a Monster manifold specifically. There are no fixed-point sets, isotropy restrictions, equivariant genera or moonshine content.

**NOVELTY**
- I ran two web searches. I did not find this packaged statement. I marked it KNOWN because the new content, (a) and (b), is textbook and the rest is the open hypothesis.
- Search 1: Hirzebruch prize question / Monster action / free orbits / equivariant maps.
  - It returned only the source problem and its status; the Monster action is open.
  - https://www.math.uwaterloo.ca/~amilivoj/rationalHirzebruchmanifold.pdf
  - https://arxiv.org/pdf/1911.10534
- Search 2: effective finite group actions / dense free orbits / equivariant interpolation by averaging.
  - The search summary reported the standard facts: principal orbits are open and dense when M is connected, and averaging gives smooth equivariant maps to representations (Mostow–Palais/Bredon type). It did not tie each fact to a URL, and I did not open the papers.
  - It found no source with the exact interpolation statement. That part is a one-line averaging argument.
  - Standard reference, from memory and not checked here: Bredon, *Introduction to Compact Transformation Groups*.
