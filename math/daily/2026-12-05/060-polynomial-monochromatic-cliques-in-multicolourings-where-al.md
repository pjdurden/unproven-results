# Polynomial monochromatic cliques in multicolourings where all colours but one omit a fixed induced subgraph

- Hypothesis: #60 Erdos-Hajnal conjecture ([file](../../hypotheses/060-erdos-hajnal-conjecture.md), [Lean](../../formal/H060.lean))
- Date: 2026-12-05
- Status: PROVED IN LEAN from the hypothesis (no extra axioms); proof attempts without the hypothesis failed (evidence, not proof); Lean also proves the converse, so result and hypothesis are equivalent; not reviewed by a human; Lean rebuild passed at 9pm but the referee DISPUTES its meaning, origin or novelty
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

## 9pm verification (clean Lean rebuild + separate agent)
Clean rebuild, axiom gate and kernel replay passed.

Blind reading:
# What the Lean code asserts

## `InducedFree H G`

H has vertex type α and G has vertex type β. `InducedFree H G` means **there is no injective map f : α → β such that, for all a and b, G.Adj (f a) (f b) ↔ H.Adj a b.** In Mathlib, `H ↪g G` is `RelEmbedding H.Adj G.Adj`. That makes it an induced embedding, not just a subgraph embedding, so non-edges must also be kept.

Degenerate cases:
- **α empty (k = 0):** the empty function is always an embedding. So `InducedFree H G` is **false for every G**, including G on an empty type.
- **α has one element:** an embedding exists exactly when β is nonempty. So `InducedFree H G` holds only when β is empty.
- **α larger than β:** no injection exists, so `InducedFree` is trivially true.

## `IsHomogeneous G s`

Either:
- every two **distinct** elements of s are adjacent in G, or
- every two distinct elements of s are non-adjacent in G.

The second case uses `Gᶜ.Adj x y ↔ x ≠ y ∧ ¬G.Adj x y`. The empty set and every singleton are homogeneous (both conditions hold vacuously). So on any nonempty vertex type, a homogeneous set of size 1 always exists.

## `Hypothesis`

It says: for every k : ℕ and every simple graph H on `Fin k`, there exist real numbers δ > 0 and c > 0 such that the following holds. For every n : ℕ and every simple graph G on `Fin n` with no induced copy of H, there is a set s ⊆ `Fin n` that is a clique or an independent set in G with c · n^δ ≤ |s|.

- **Constants:** δ and c depend only on (k, H) and not on n. No upper bound is placed on δ or c. In practice, whenever H-free graphs exist on `Fin 1` (that is, k ≥ 2), c ≤ 1 is forced.
- **Power:** `n ^ δ` is `Real.rpow` with a natural-number base cast to ℝ, which is non-negative, so there are no junk values from negative bases. When n = 0, `0 ^ δ = 0` because δ ≠ 0, so the inequality becomes 0 ≤ 0 with s = ∅. The n = 0 case is trivially satisfied.
- **k = 0:** `InducedFree` is never true, so the inner statement is vacuous. Any δ and c work.
- **k = 1:** H-free graphs exist only for n = 0, which is trivial (see above).
- **k = 2:** G must be complete or empty, so s = all vertices works with δ = c = 1.
- **Graphs covered:** only finite graphs labelled by `Fin n`. That loses nothing, because the property is invariant under relabelling.
- **Accuracy:** this is a faithful statement of the **Erdős–Hajnal conjecture**, which is an **open problem**. The extra constant c is harmless: it can be absorbed by shrinking δ, apart from small n, where c just needs to be small.

## `Result`

It says: for every k : ℕ → ℕ, every family of graphs H i on `Fin (k i)` (i ∈ ℕ), and every r : ℕ, there exist δ > 0 and c > 0 such that the following holds. For every n : ℕ and every sequence of graphs G 0, G 1, … on `Fin n`, suppose:

1. **Covering:** every pair of distinct vertices u ≠ v is adjacent in **at least one** of G 0, …, G r. There are **r + 1** classes, indexed 0 to r inclusive, and they may overlap. This is a covering, not a partition.
2. **Forbidden subgraphs:** for each i **strictly less than r**, G i has no induced copy of H i.

Then for some i ≤ r, G i contains a clique s with c · n^δ ≤ |s|.

Edge cases and details:
- **The last class G r is completely unconstrained.** H i for i ≥ r and G i for i > r play no role. The constants may depend on the whole infinite family H, but only H 0, …, H (r−1) matter.
- **Some k i = 0 with i < r:** hypothesis 2 is false, so the statement is vacuous.
- **r = 0:** G 0 must be adjacent on all distinct pairs, so `Finset.univ` is a clique of size n. This is trivially true with δ = c = 1.
- **n = 0:** trivially true, as in `Hypothesis`.
- **The docstring is accurate** about the indexing ("first r classes", "cover all pairs").

## How `Result` relates to `Hypothesis`

Despite its name, **`Result` is equivalent to `Hypothesis`**, so it is exactly as open as the Erdős–Hajnal conjecture. It is not a proved theorem.

- **`Result` ⇒ `Hypothesis`:** take r = 1, k i := k, H i := H, G 0 := G and G i := Gᶜ for i ≥ 1. The covering condition holds, and G 0 is H-free. A clique in G 0 or in Gᶜ is a homogeneous set.
- **`Hypothesis` ⇒ `Result`:** use induction on the classes.
  1. Apply `Hypothesis` to G 0, which is H 0-free. This gives a homogeneous set S₀ of size at least c₀ · n^δ₀.
  2. If S₀ is a clique in G 0, stop. Otherwise S₀ is independent in G 0, so every pair inside S₀ is covered by G 1, …, G r.
  3. Repeat on G 1 restricted to S₀. Inducedness carries over to the restriction.
  4. After r steps, either some G i with i < r has a clique, or the final set is a clique in G r.

  The final size is polynomial, with exponent δ₀ · δ₁ ⋯ δ_{r−1}.

So if `Result` is presented as a proved theorem, it would amount to a proof of Erdős–Hajnal. Read honestly, it is a restatement of the conjecture in multicolour form.

Referee:
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH.** The English claim matches `Result` exactly:
  - There are r+1 colour classes, and they may overlap.
  - The covering condition applies only to distinct pairs.
  - Only classes i < r must be H_i-free. G_r has no restriction.
  - The conclusion is a clique of size at least c·n^δ in some class i ≤ r.
  - The constants depend on the whole family H, but only H_0…H_{r−1} matter, and the claim says nothing beyond that.
  - The claim's remark that unrestricted colourings only guarantee logarithmic cliques is background, not part of what is claimed.
- **FROM_WILD: NO.** The hypothesis is used for real, not as decoration. But the Result is just the Erdős–Hajnal conjecture restated:
  - **Result implies the hypothesis.** Take r = 1, G_0 = G and G_1 = Gᶜ. This direction is proved in Lean (the `reverse` theorem).
  - **The hypothesis implies the Result.** Apply Erdős–Hajnal r times, shrinking to the independent set each time. That gives exponent δ_0⋯δ_{r−1}. This is the standard way to iterate any polynomial Ramsey bound and needs no new idea.
  - So the Result is a multicolour restatement that is exactly as strong as the conjecture. Nothing beyond the hypothesis is learned. Under the rule that a restatement or equivalent form counts as NO, it fails.
  - The intended "If true" consequence was about perfect induced subgraphs. This result is not that consequence.
- **NOVELTY: NOT FOUND, but very likely folklore.** I found no source stating this exact formulation: r+1 covering classes where each of the first r omits a fixed induced subgraph.
  - The literature's "multicolour Erdős–Hajnal" is a different conjecture. It concerns edge-coloured K_n that avoid a fixed coloured pattern, and its homogeneous sets miss a colour (Axenovich–Weber, arXiv 2311.03249; Axenovich–Snyder–Weber, arXiv 2005.09269; Fox–Grinshpun–Pach on rainbow triangles, arXiv 1303.2951).
  - The iteration used here is a routine argument that experts would treat as obvious. It would not count as a publishable result.
- **Verdict:** Not worth keeping. It is a correct but trivial reformulation that is equivalent to the hypothesis.

Sources:
- [arXiv 2311.03249 – A note on multicolour Erdős–Hajnal conjecture](https://arxiv.org/abs/2311.03249)
- [arXiv 2005.09269 – Erdős–Hajnal for three colors and multiple forbidden patterns](https://arxiv.org/abs/2005.09269)
- [arXiv 1303.2951 – Erdős–Hajnal for rainbow triangles](https://arxiv.org/pdf/1303.2951)
- [Wikipedia – Erdős–Hajnal conjecture](https://en.wikipedia.org/wiki/Erd%C5%91s%E2%80%93Hajnal_conjecture)
