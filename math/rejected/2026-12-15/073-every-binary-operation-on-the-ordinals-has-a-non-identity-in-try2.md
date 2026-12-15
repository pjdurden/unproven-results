# Every binary operation on the ordinals has a non-identity increasing homomorphism defined on arbitrarily large closed cardinals

- Hypothesis: #73 Vopenka's principle ([file](../../hypotheses/073-vopenka-s-principle.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-15
- Status: REJECTED
- Lean: [073-every-binary-operation-on-the-ordinals-has-a-non-identity-in-try2.lean](073-every-binary-operation-on-the-ordinals-has-a-non-identity-in-try2.lean)

## Result

Let F be any binary operation on the class of all ordinals, with no definability, continuity or algebraic law assumed. Then for every cardinal μ there are a cardinal κ > μ and a map j on the ordinals below κ such that:

- κ is closed under F: if a, b < κ then F(a, b) < κ;
- j is strictly increasing on κ;
- j(F(a, b)) = F(j(a), j(b)) for all a, b < κ;
- j is not the identity: j(a) ≠ a for some a < κ.

So no binary operation can make the ordinals rigid. However cleverly F is chosen to pin every ordinal down, some large initial segment can be moved by an order preserving homomorphism.

The hypothesis compares two different members of a class of relational structures. The result concerns one operation and a nontrivial self-similarity of it.

## How it follows from the hypothesis

1. **Closed cardinals.** Above every ordinal there is a cardinal κ closed under F. Iterate a bounding function countably often and take the least cardinal above all stages (`bdd`, `step`, `closed_above`).
2. **Coding.** For a closed κ and a marked ordinal m < κ, build one binary relation on a set of nodes. There is a point for each a < κ, two nodes `src a b` and `tgt a b` for each pair, and one node `star`.
   - Points are ordered as ordinals and are exactly the nodes without loops.
   - `src a b` receives an edge from a and sends edges to b and to `tgt a b`.
   - `tgt a b` sends an edge to F(a, b).
   - `star` receives an edge from every point and sends one to the marked point m.
3. **Decoding.** Any injection between two such structures that preserves and reflects the relation sends points to points, `src a b` to `src (h a) (h b)`, `tgt a b` to `tgt (h a) (h b)`, and `star` to `star`. Hence it induces a strictly increasing map h that commutes with F and sends marked point to marked point (`key`, `transfer`).
4. **Increasing maps do not decrease ordinals.** By well-founded induction, a ≤ h(a) (`le_of_incr`). So an embedding from the structure marked ν to the one marked ν' forces ν ≤ ν'.
5. **A proper class.** For each ordinal ν choose a closed κ(ν) above μ, ν and 1, and code it with mark ν. By step 4 in both directions, equal structures have equal marks. The class is therefore indexed injectively by all ordinals and is not set-sized.
6. **Use of the hypothesis.** It gives two distinct members, marked ν ≠ ν', and an elementary embedding between them. Decoding gives an increasing h on κ(ν) that commutes with F. Since h(ν) = ν' ≠ ν, it is not the identity.

## Why the hypothesis is needed

This section is an informal argument and is not part of the Lean proof. It shows that the result fails when V = L and `Type` is read as the sets below an inaccessible cardinal λ, that is, as L_λ.

Use the canonical well-order of L to identify the elements of L_λ with the ordinals below λ. Take Skolem functions for L_λ together with the characteristic functions of all formulas. These are countably many finitary operations on λ, and a single binary operation F can be chosen so that all of them are compositions of F. Let κ be an uncountable cardinal closed under F, and let j be as in the result. Then L_κ is an elementary submodel of L_λ, and j induces a nontrivial elementary embedding of L_κ into L_λ.

Let δ be the least ordinal moved by j. Every natural number and ω are definable, hence fixed, so δ > ω. Since δ < κ, κ is a cardinal and V = L, every subset of δ lies in L_κ, and so does every sequence of fewer than δ such subsets. The family of all X ⊆ δ with δ ∈ j(X) is then a δ-complete nonprincipal ultrafilter on δ, so δ is a measurable cardinal. Scott's theorem says there are no measurable cardinals under V = L, a contradiction.

So the result cannot be proved from ordinary set theory with an inaccessible cardinal, if that theory is consistent. The hypothesis enters the proof exactly once, in step 6, and that is where the non-identity map comes from.

```lean
/-- For every binary operation `F` on the class of all ordinals and every cardinal `μ`
there is a cardinal `κ` above `μ`, closed under `F`, and a map `j` which on the ordinals
below `κ` is strictly increasing, commutes with `F`, and is not the identity. -/
def Result : Prop :=
  ∀ (F : Ordinal.{0} → Ordinal.{0} → Ordinal.{0}) (μ : Cardinal.{0}),
    ∃ κ : Cardinal.{0}, μ < κ ∧
      (∀ a < κ.ord, ∀ b < κ.ord, F a b < κ.ord) ∧
      ∃ j : Ordinal.{0} → Ordinal.{0},
        (∀ a < κ.ord, ∀ b < κ.ord, a < b → j a < j b) ∧
        (∀ a < κ.ord, ∀ b < κ.ord, j (F a b) = F (j a) (j b)) ∧
        ∃ a < κ.ord, j a ≠ a
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**Match.** The four bullets are the four clauses of `Result`.
- The quantifiers agree: every F, every μ, some κ > μ.
- `j` takes values in all ordinals, not necessarily below κ. The English never says it is a self-map of κ, though "self-similarity" slightly suggests it.
- "Ordinals" means `Ordinal.{0}`, the proper-class reading used in the hypothesis.

**From_wild.** The answer is NO because the result is a restatement or special case of the hypothesis. It is not NO because the result is provable without it.
- **The independence argument looks right.** I checked it only informally. If F codes Skolem functions for L_λ, then `j` gives a nontrivial elementary embedding L_κ → L_λ. Its critical point would be measurable, which is impossible under V = L. So the result needs large-cardinal strength, and the hypothesis is not decorative in that sense.
- **It is a direct instance of a listed equivalent form.** Wikipedia gives this version of Vopěnka's principle: for every predicate P and proper class S of ordinals, there is a nontrivial elementary j: (V_κ, ∈, P) → (V_λ, ∈, P) with κ, λ in S.
  - Take P = the graph of F, and S = the cardinals above μ closed under F.
  - Restrict `j` to the ordinals. It is increasing, commutes with F and moves some ordinal, which is `Result`.
- **The converse also appears to hold (my sketch, not Lean-checked).**
  - Given a proper class of binary structures, choose distinct members s_a indexed by the ordinals, with carriers that are initial ordinals.
  - Let one binary F generate the countably many operations giving |s_a|, the truth values of all formulas in s_a, and Skolem functions, uniformly in a. Coding countably many finitary operations by one binary operation is a standard Sierpiński-type fact.
  - Take an uncountable closed κ and a < κ with j(a) ≠ a. Then `j` restricts to an elementary embedding s_a → s_{j(a)} between distinct members.
  - So `Result` is Vopěnka's principle in different notation, not a new consequence.
- **The proof shows the same thing.** It applies the hypothesis once, to the class of structures (κ, <, F, ν) coded as graphs, and reads off the embedding. The rest is coding and a marked point that forces non-identity. Elementarity is used only to preserve and reflect one relation.

**Novelty.** I found no source stating this for a single binary operation on the ordinals with an increasing homomorphism. The search was limited: three web searches and one page fetch. I did not check Kanamori's *The Higher Infinite*, which is cited for the "natural sequences" version and is the likeliest place for a near-identical statement. NOT FOUND covers the wording only, since the content follows at once from the known form above.

**Searches**
- Vopěnka's principle with natural sequences, critical points and A-extendible cardinals
- Vopěnka's principle with a binary operation on the ordinals and an order-preserving homomorphism
- Vopěnka's principle with algebras on ordinals, Skolem functions and a class predicate

**Sources**
- [Wikipedia: Vopěnka's principle](https://en.wikipedia.org/wiki/Vop%C4%9Bnka's_principle): the predicate version used above
- [Hamkins, arXiv 1606.03778](https://arxiv.org/pdf/1606.03778): Vopěnka's principle is equivalent to an A-extendible cardinal existing for every class A (seen in search results only)
- [arXiv 1706.00843](https://arxiv.org/pdf/1706.00843) and [arXiv 2109.06079](https://arxiv.org/pdf/2109.06079): search results attribute the natural-sequences restatement, citing Kanamori, to these; I did not open either
- [nLab: Vopěnka's principle](https://ncatlab.org/nlab/show/Vop%C4%9Bnka's+principle): appeared in the search results, not opened

**Recommendation.** Do not keep it as a new consequence. It could be kept as an elementary reformulation of Vopěnka's principle if the converse were also proved in Lean and the claim presented as an equivalence.
