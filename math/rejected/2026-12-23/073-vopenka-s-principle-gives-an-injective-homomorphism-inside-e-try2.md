# Vopenka's principle gives an injective homomorphism inside every ordinal-indexed family of groups

- Hypothesis: #73 Vopenka's principle ([file](../../hypotheses/073-vopenka-s-principle.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [073-vopenka-s-principle-gives-an-injective-homomorphism-inside-e-try2.lean](073-vopenka-s-principle-gives-an-injective-homomorphism-inside-e-try2.lean)

## Result
Take any family of groups (G α), one for each ordinal α, with each G α living in `Type`. Then there are two different ordinals α ≠ β and an injective group homomorphism G α → G β.

## How it follows from the hypothesis
1. **Encoding a group as a structure with one binary relation.** For a group G, the carrier is G ⊕ (G × G). An element `inl a` stands for a group element. An element `inr (a,b)` stands for a pair. The relation R is:
   - `inl a R inr p` exactly when p.1 = a.
   - `inr p R inl b` exactly when p.2 = b.
   - `inr p R inr q` exactly when p = q, or q is the diagonal pair (p.1·p.2, p.1·p.2).
   - There are no edges between two `inl` elements.

   So pair-points have loops and element-points do not. Multiplication is stored as an edge from a pair to the diagonal pair of its product. This defines `encGrp G : BinStr`.
2. **Decoding (`decodeFun`).** Let e be an injective map from enc G to enc H that preserves R and its negation.
   - e sends element-points to element-points, because of the loops. Define f by e(inl a) = inl (f a).
   - The coordinate edges force e(inr (a,b)) = inr (f a, f b).
   - f is injective because e is injective.
   - The edge from (a,b) to (ab,ab) gives a choice: either f(ab) = f a · f b, or (f a, f b) = (f(ab), f(ab)). In the second case injectivity gives a = b = ab, so a = b = 1.
   - If G has an element c ≠ 1, look at the pair (1,c). This forces f 1 = 1, so f is a homomorphism. If G is trivial, the trivial homomorphism is injective.
3. **Elementary embeddings are such maps (`decode`).** An elementary embedding is injective (`φ.injective`) and preserves the relation in both directions (`φ.map_rel`).
4. **Applying the hypothesis.** Let E α = encGrp (G α).
   - If E is injective, then Ordinal.{0} injects into its range. So the range is not small (`not_small_ordinal`, `small_of_injective`). Vopenka's principle then gives E α ≠ E β, which forces α ≠ β, together with an elementary embedding E α → E β. Step 3 turns that embedding into the injective homomorphism.
   - If E is not injective, then E α = E β for some α ≠ β. Rewriting turns the identity map into an elementary embedding, and step 3 applies again.

## Why the hypothesis is needed
Result does not say anything about binary relations. It is a rigidity-failure statement about the category of groups and injective homomorphisms. The groups in the family may have any sizes and any isomorphism types, so no counting or pigeonhole argument produces a map between two of them. In the proof, the hypothesis is the only source of the map G α → G β. The proof also needs real work beyond applying the hypothesis: it has to transfer Vopenka's principle from one binary relation to groups. That takes a coding in which multiplication becomes binary-relation data through an auxiliary sort of pairs, and a decoding argument that rebuilds a homomorphism from any relation-preserving injection. The decoding has to handle the degenerate loop at (1,1) separately.

```lean
/-- In every ordinal-indexed family of groups, some member embeds as a subgroup
(via an injective homomorphism) into a member with a different index. -/
def Result : Prop :=
  ∀ (G : Ordinal.{0} → Type) [∀ α, Group (G α)],
    ∃ α β : Ordinal.{0}, α ≠ β ∧ ∃ f : G α →* G β, Function.Injective f
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim says the same thing as the Lean `Result`. For any family of groups G : Ordinal.{0} → Type there are α ≠ β and an injective homomorphism G α →* G β. Nothing is overstated.
- **From wild: no, because Result is a special case of Vopěnka's principle.** The standard statement of Vopěnka's principle covers proper classes of structures in any fixed first-order language, not just one binary relation. Groups are such structures. An elementary embedding of groups is an injective homomorphism. So "some G α embeds into some G β" is that general statement applied to the language of groups, weakened in two ways:
  - it only asks for an embedding, not an elementary one;
  - the family may repeat members, and then the result is trivial (the proof handles that case with the identity map).
- **The coding is not new.** The `encGrp`/`decodeFun` construction is the textbook reduction from any finitary language to a single binary relation, run in reverse. It is careful Lean work, including the (1,1) loop case. But the claim that the hypothesis is "the only source of the map" is just the hypothesis applied to groups. The fact that no ZFC pigeonhole argument exists only shows that Result is not provable in ZFC. It does not show that anything beyond the hypothesis was proved.
- **Uncertain point.** I did not check whether Result is actually equivalent to Vopěnka's principle, i.e. whether ¬VP gives a proper class of groups none of which embeds into another. That question does not change the verdict: Result is still an instance of a known form of the hypothesis.
- **Novelty.** The general form ("for every proper class of first-order structures in a fixed language, one embeds elementarily into another") appears in Wikipedia, nLab and Hamkins' arXiv papers. Applying it to groups is immediate. My search ("Vopěnka's principle proper class of groups one embeds into another") found no paper that states the group case on its own, but it adds nothing to the known general form. Not worth keeping.

Sources:
- [Vopěnka's principle – Wikipedia](https://en.wikipedia.org/wiki/Vop%C4%9Bnka%27s_principle)
- [nLab: Vopěnka's principle](https://ncatlab.org/nlab/show/Vopenka's principle)
- [Hamkins et al., The Vopěnka principle is inequivalent to but conservative over the Vopěnka scheme (arXiv:1606.03778)](https://www.arxiv.org/abs/1606.03778)
- [A model of the generic Vopěnka principle in which the ordinals are not Mahlo (arXiv:1706.00843)](https://arxiv.org/pdf/1706.00843)
