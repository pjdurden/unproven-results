# Under Vopěnka's principle, the isolated members of any class of binary structures form only a set

- Hypothesis: #73 Vopenka's principle ([file](../../hypotheses/073-vopenka-s-principle.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [073-under-vop-nka-s-principle-the-isolated-members-of-any-class-try1.lean](073-under-vop-nka-s-principle-the-isolated-members-of-any-class-try1.lean)

## Result
Take any class S of structures with one binary relation, where S may be a proper class. Call a member A of S *isolated* in S when one of these holds:
- A elementarily embeds into no other member of S, or
- no other member of S elementarily embeds into A.

Then the isolated members of S form a set (in Lean: the subtype is `Small.{0}`). So in every proper class of graphs, all members outside a set-sized part both embed elementarily into another member and receive an elementary embedding from another member. The converse also holds: this statement implies Vopěnka's principle, so the two are equivalent.

## How it follows from the hypothesis
1. Let E₁ be the members of S that elementarily embed into no other member of S. Suppose E₁ is not set-sized. Vopěnka's principle applied to E₁ gives distinct A, B in E₁ with an elementary embedding A → B. B is in S, so this contradicts A ∈ E₁. Hence E₁ is small.
2. Let E₂ be the members of S that receive no elementary embedding from another member of S. Suppose E₂ is not set-sized. Vopěnka's principle applied to E₂ gives distinct A, B in E₂ with an elementary embedding A → B. A is in S, so this contradicts B ∈ E₂. Hence E₂ is small.
3. Every isolated member lies in E₁ ∪ E₂. A union of two small sets is small, and a subset of a small set is small. So the isolated members of S form a set.
4. Converse: suppose S is not set-sized. If every member of S were isolated, S would be contained in a small set and so would be small. So some A ∈ S is not isolated. In particular, A embeds elementarily into some other member B ∈ S, which is exactly what Vopěnka's principle asks for.

## Why the hypothesis is needed
Without large cardinals, ZFC cannot rule out a proper class of pairwise rigid binary structures with no elementary embeddings between distinct members. If ZFC is consistent, it is consistent that such a class exists (for example, the rigid classes of graphs built by Vopěnka, Pultr and Hedrlín when measurable cardinals do not exist). Every member of such a class is isolated, so the isolated part is a proper class and the Result fails. Step 4 shows the Result gives back the full hypothesis, so it cannot be proved from weaker assumptions.

```lean
/-- `A` elementarily embeds into `B`. -/
def Emb (A B : BinStr) : Prop :=
  Nonempty (FirstOrder.Language.ElementaryEmbedding binLang A.carrier B.carrier)

/-- Members of `S` that embed elementarily into no other member, or receive no
elementary embedding from any other member. -/
def Exceptional (S : Set BinStr) : Set BinStr :=
  {A | A ∈ S ∧ ((∀ B ∈ S, A ≠ B → ¬ Emb A B) ∨ (∀ B ∈ S, A ≠ B → ¬ Emb B A))}

def Result : Prop := ∀ S : Set BinStr, Small.{0} ↥(Exceptional S)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The heading and the first paragraph of the English do match `Result`. They say that, for any `S`, the members that either embed elementarily into no other member or receive an embedding from no other member form a `Small.{0}` collection. But the English then says "The converse also holds… so the two are equivalent," and step 4 and the last section lean on that. `Result` as written in Lean states only one direction. Nothing in the Lean shows that `Result → Hypothesis`. So the English claims more than `Result` says, and the answer is NO. A smaller point: the English speaks of "graphs" and "classes," but the Lean models a class as a `Set BinStr` in `Type 1` and "set" as `Small.{0}`. That is the usual universe-for-sets choice, so it is not itself a mismatch.
- **FROM_WILD:** It does use the large-cardinal hypothesis, but only by restating it. The proof applies Vopěnka's principle (VP) once to each of two subclasses that are defined to have no embeddings among their members. Each application gives a contradiction, and the rest is the fact that a union of two small sets is small. The English itself says the statement is equivalent to VP. An equivalent reformulation or near-restatement falls under "restatement or special case," so the answer is NO. Nothing new comes out of the wild part beyond VP itself.
- **NOVELTY:** This is a routine variant of VP and is folklore. Standard equivalents include "every proper class of structures has two distinct members with an elementary embedding between them" (Wikipedia) and "every discrete full subcategory of a locally presentable category is small" (nLab). That second form is essentially the "no embedding in or out ⇒ small" idea. Applying VP to the subclass of non-embedding members is the standard one-line way to move between these versions. I found no source with this exact either/or "isolated" wording, but it adds nothing substantive.
- Searches: "Vopěnka's principle equivalent formulation every proper class all but a set of members elementarily embed into another member."
- Sources: [Wikipedia – Vopěnka's principle](https://en.wikipedia.org/wiki/Vop%C4%9Bnka%27s_principle), [nLab – Vopěnka's principle](https://ncatlab.org/nlab/show/Vop%C4%9Bnka%27s%20principle), [Gitman–Hamkins, arXiv:1606.03778](https://arxiv.org/abs/1606.03778)
- **Verdict:** Not worth keeping. It is a near-tautological reformulation of the hypothesis, and the English claims more than the Lean `Result`.
