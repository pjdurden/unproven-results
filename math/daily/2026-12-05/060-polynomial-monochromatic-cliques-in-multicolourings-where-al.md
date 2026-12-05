# Polynomial monochromatic cliques in multicolourings where all colours but one omit a fixed induced subgraph

- Hypothesis: #60 Erdos-Hajnal conjecture ([file](../../hypotheses/060-erdos-hajnal-conjecture.md), [Lean](../../formal/H060.lean))
- Date: 2026-12-05
- Status: PROVED IN LEAN from the hypothesis (no extra axioms); proof attempts without the hypothesis failed (evidence, not proof); Lean also proves the converse, so result and hypothesis are equivalent; not reviewed by a human
- Lean: [060-polynomial-monochromatic-cliques-in-multicolourings-where-al.lean](060-polynomial-monochromatic-cliques-in-multicolourings-where-al.lean)

## Result
Fix any sequence of finite graphs H₀, H₁, H₂, … and any number r. Then there are constants δ > 0 and c > 0 with the following property. Take any n and any graphs G₀, …, G_r on the same n vertices. (They can be read as colour classes of the edges of Kₙ, and they may overlap.) Suppose they cover every pair of distinct vertices, and suppose that for each i < r the colour class G_i has no induced copy of H_i. The last colour G_r has no restriction. Then some colour i ≤ r has a clique of size at least c·n^δ.

Without any restriction on the colours, the best monochromatic clique you can guarantee in an (r+1)-colouring is logarithmic in n. The Result says that if every colour except one omits some fixed induced pattern, the guarantee becomes polynomial, and the remaining colour can be anything.

## How it follows from the hypothesis
1. **Homogeneous sets inside any vertex subset** (`hom_in_subset`). Let G be H-free and let s be any vertex set. Identify s with `Fin |s|` using `s.equivFin` and pull G back along this injection. Composing graph embeddings shows the pulled-back graph is still H-free. The hypothesis gives a homogeneous set in it, and mapping that set forward gives t ⊆ s with c·|s|^δ ≤ |t| that is a clique or an independent set in G. We may also assume δ ≤ 1 (`rpow_mono_nat`).
2. **Induction on r** (`multi`). The statement is proved for every vertex subset s whose pairs are all covered by colours 0..r. Base case r = 0: every pair in s has colour 0, so s itself is a clique of size |s| = 1·|s|¹.
3. **Inductive step.** Apply step 1 to colour 0, which is H₀-free, inside s. This gives t ⊆ s with c·|s|^δ ≤ |t|.
   - If t is a clique in colour 0, we are done, because the new exponent δe' is at most δ.
   - If t is independent in colour 0, then every pair in t is covered by colours 1..r+1. Re-index those colours as 0..r, with the forbidden graphs shifted to H₁, H₂, …, and apply the induction hypothesis to t. That gives a clique of size at least a'·|t|^{e'} ≥ a'·(c|s|^δ)^{e'} = a'c^{e'}·|s|^{δe'}.
   - The new constants are e = δe' and a = min(c, a'c^{e'}).
4. **Conclusion** (`main`). Apply step 3 with s = all n vertices.

## Why the hypothesis is needed
Take r = 1, G₀ = G and G₁ = Gᶜ. Then the Result says exactly that every H-free graph has a clique or an independent set of size c·n^δ, which is the Erdős–Hajnal conjecture. The `reverse` theorem below proves this direction in Lean, so proving the Result outright would settle an open problem. In the other direction, each round of the iteration uses the polynomial bound from the hypothesis on a colour that is H_i-free. Unconditional bounds of the form e^{c√log n} get much weaker when they are nested r times, and they give no polynomial guarantee at all.

```lean
/-- Multicolour polynomial Ramsey: colour classes `G 0, …, G r` cover all pairs of
`Fin n`, and each of the first `r` classes omits a fixed induced subgraph `H i`;
then some class has a clique of size at least `c * n ^ δ`. -/
def Result : Prop :=
  ∀ (k : ℕ → ℕ) (H : ∀ i, SimpleGraph (Fin (k i))) (r : ℕ),
    ∃ δ : ℝ, 0 < δ ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (G : ℕ → SimpleGraph (Fin n)),
        (∀ u v : Fin n, u ≠ v → ∃ i ≤ r, (G i).Adj u v) →
        (∀ i < r, InducedFree (H i) (G i)) →
        ∃ i ≤ r, ∃ s : Finset (Fin n),
          (G i).IsClique (s : Set (Fin n)) ∧ c * (n : ℝ) ^ δ ≤ (s.card : ℝ)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: NOT FOUND
NOTES:
- **Match.** The English matches the Lean statement and claims nothing extra:
  - The H_i come from an arbitrary ℕ-indexed family. δ and c depend only on (H, r).
  - Pairs are covered by colours i ≤ r, and the colours may overlap.
  - Only colours i < r must be induced-H_i-free. Colour r has no restriction.
  - The conclusion is a clique (not a homogeneous set) of size at least c·n^δ in some colour i ≤ r.
  - The n = 0 case is harmless, since c·0^δ = 0.
  - The remarks about the logarithmic bound and the `reverse` direction are commentary, not part of the claim.
- **From the wild part.** Set r = 1, G₀ = G and G₁ = Gᶜ. The Result then gives back the Erdős–Hajnal conjecture exactly, so the Result is equivalent to an open problem. No known mathematics proves it. The hypothesis is applied r times inside the induction, so it does real work and is not decorative.
- **Caveat.** The step from the hypothesis to the Result is a routine iteration: take a homogeneous set in colour 0, and if it is independent, drop colour 0 and recurse with exponents multiplying. Any specialist would call this a folklore-level corollary. It is a mild generalisation of the conjecture, but it doesn't add depth.
- **Novelty.**
  - Search: "Erdős–Hajnal multicolor equivalent each color class induced H-free polynomial monochromatic clique".
  - The usual multicolour Erdős–Hajnal conjecture is a different statement. It forbids a fixed coloured clique pattern and asks for a large set of vertices that misses one colour (Fox–Grinshpun–Pach; Axenovich–Weber; Axenovich–Snyder–Weber).
  - I found no source that states this "each colour except one is induced-H_i-free" formulation. It is probably implicit folklore, but I couldn't find it written down.
- **Verdict.** It is correct and genuinely conditional on Erdős–Hajnal, but low value: an easy reformulation-level corollary that is equivalent to the hypothesis. It is weak as a keeper.

Sources:
- [The Erdős–Hajnal conjecture for rainbow triangles (Fox–Grinshpun–Pach)](https://arxiv.org/pdf/1303.2951)
- [Erdős–Hajnal for three colors and multiple forbidden patterns](https://arxiv.org/abs/2005.09269)
- [Axenovich–Weber (KIT)](https://publikationen.bibliothek.kit.edu/1000179618/157302478)
- [Bucić–Fox–Pham, arXiv 2403.08303](https://www.arxiv.org/abs/2403.08303)
- [arXiv 2311.03249](https://arxiv.org/abs/2311.03249)
- [Rainbow triangles in projective geometries](https://arxiv.org/pdf/2505.13781)
