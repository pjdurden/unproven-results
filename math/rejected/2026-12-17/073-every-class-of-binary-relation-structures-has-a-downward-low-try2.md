# Every class of binary-relation structures has a downward Lowenheim-Skolem cardinal

- Hypothesis: #73 Vopenka's principle ([file](../../hypotheses/073-vopenka-s-principle.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [073-every-class-of-binary-relation-structures-has-a-downward-low-try2.lean](073-every-class-of-binary-relation-structures-has-a-downward-low-try2.lean)

## Result
Let S be any class of structures with one binary relation. S may be a proper class. Then there is a cardinal κ such that every member A of S with more than κ elements receives an elementary embedding from some other member B of S whose underlying set is strictly smaller than A's.

This is a downward Lowenheim-Skolem theorem for an arbitrary class instead of for the models of a first-order theory. The class needs no definability or closure property. Above a set-sized bound, every member contains a strictly smaller member of the same class as an elementary substructure, up to isomorphism.

## How it follows from the hypothesis
1. Call A ∈ S *bad* if no member of S of strictly smaller cardinality embeds elementarily into A. Let C be the set of cardinals of bad members.
2. Claim: C is bounded above. Suppose it is not. For each c ∈ C, choose a bad member g(c) of cardinality exactly c.
3. The map c ↦ g(c) is injective, because the cardinality of g(c) recovers c. If the range of g were small, C would be small too. A small set of cardinals is bounded above, which contradicts the assumption in step 2. So the range of g is not small.
4. Apply Vopenka's principle to the range of g. This gives c and d with g(c) ≠ g(d) and an elementary embedding g(c) → g(d).
5. Elementary embeddings are injective, so c ≤ d. Also c ≠ d, since otherwise g(c) = g(d). So c < d.
6. So g(c) ∈ S is strictly smaller than g(d) and embeds elementarily into it. This contradicts g(d) being bad, so C is bounded.
7. Let κ = sup C. If A ∈ S has cardinality above κ, then A is not bad, so the required smaller member B exists.

## Why the hypothesis is needed
ZFC proves that there are proper classes of rigid structures, for example rigid graphs of unboundedly large size where no member embeds into a different one. Take S to be such a class. No member receives an embedding from a smaller member, so no bound κ exists and the Result fails for S. The bound comes from a single use of Vopenka's principle (step 4), applied to a class built from S by choosing one member per cardinality. That choice is what turns "some two members embed" into "one embeds into another with a strict drop in size".

```lean
/-- Downward Lowenheim-Skolem property for an arbitrary class of binary-relation
structures: above some cardinal bound, every member receives an elementary embedding
from a strictly smaller member of the class. -/
def Result : Prop :=
  ∀ S : Set BinStr, ∃ κ : Cardinal.{0}, ∀ A ∈ S, κ < Cardinal.mk A.carrier →
    ∃ B ∈ S, Cardinal.mk B.carrier < Cardinal.mk A.carrier ∧
      Nonempty (FirstOrder.Language.ElementaryEmbedding binLang B.carrier A.carrier)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**1. MATCH: NO.** The "## Result" paragraph matches the Lean `Result`. B is a different member from A because its cardinality is strictly smaller. "Up to isomorphism" is a fair reading of an elementary embedding. But the English also makes a claim that Result doesn't contain, and that claim is false. It says: "ZFC proves that there are proper classes of rigid structures… where no member embeds into a different one… so … the Result fails." A proper class of binary structures with no elementary embedding between distinct members is exactly what ¬VP asserts. If ZFC proved that, VP would be refutable in ZFC. But VP is consistent relative to large cardinals: it holds if κ is a Vopěnka cardinal and you work in V_κ. ZFC only proves that ¬VP is consistent (for example, it holds in L). It does not prove ¬VP. So the "why the hypothesis is needed" section overstates what is known, and Result doesn't say it. Since the English claims more than Result, MATCH is NO.

**2. FROM_WILD: NO.** Result uses the hypothesis in an essential way, but Result is just an equivalent restatement of the hypothesis. The converse direction is quick:
- Suppose S is non-small and has no elementary embeddings between distinct members.
- If the cardinalities in S were bounded, there would be only a small set of isomorphism types. Then two distinct members of S would be isomorphic, which gives an embedding. So the cardinalities in S are unbounded.
- Apply Result to S and take a member A above κ. Result gives a smaller B in S with B ↪ A, and B ≠ A. That contradicts the assumption on S.

So over the Lean setup, Result ⇔ Hypothesis. The proof in steps 1–7 is the standard one-member-per-cardinality argument that VP gives Löwenheim–Skolem–Tarski-type numbers. This is a restatement (a "Löwenheim–Skolem number for every class" form of VP), not a new consequence. The rule says restatements get NO.

**3. NOVELTY: KNOWN.** VP is known to be equivalent to downward Löwenheim–Skolem(–Tarski) numbers existing for all abstract logics. This is attributed to Stavi (unpublished) and to Makowsky, *Vopěnka's principle and compact logics* (JSL 1985). Result is that statement for an arbitrary class of structures with one binary relation. That is the same as asking for an LST number for the logic "first-order logic plus a predicate for membership in S." Recent papers state the same kind of equivalence for weak VP and Löwenheim–Skolem properties.

Sources:
- Search: "Vopenka's principle equivalent every class of structures Löwenheim-Skolem number Makowsky" (standard)
- https://en.wikipedia.org/wiki/Vop%C4%9Bnka%27s_principle
- https://www.cambridge.org/core/services/aop-cambridge-core/content/view/B95D82A33C8D715E042F24CE73CF2361/S0022481222000421a.pdf/the-weak-vopenka-principle-for-definable-classes-of-structures.pdf
- https://arxiv.org/html/2604.21678v1 (weak VP ⇔ Löwenheim–Skolem numbers for class logics)
- https://arxiv.org/pdf/2402.15788 (Outward compactness, cites Makowsky: VP ⇔ every logic has a strong compactness cardinal)
- https://arxiv.org/pdf/2404.10455

Verdict: not worth keeping. It is a known reformulation of VP, equivalent to the hypothesis, and its English write-up makes a false claim about what ZFC proves.
