# Under Vopěnka's principle every hereditary property of binary relations is defined by a set of forbidden substructures

- Hypothesis: #73 Vopenka's principle ([file](../../hypotheses/073-vopenka-s-principle.md), [Lean](../../formal/H073.lean))
- Date: 2026-11-30
- Status: REJECTED
- Lean: [073-under-vop-nka-s-principle-every-hereditary-property-of-binar-try2.lean](073-under-vop-nka-s-principle-every-hereditary-property-of-binar-try2.lean)

## Result
Let P be any property of binary relations (a type `V` with a relation `r : V → V → Prop`) that is closed under induced substructures. That means: if `(V, r)` embeds into `(W, s)` by an injective map that preserves and reflects the relation, and `(W, s)` has P, then `(V, r)` has P. Then there is a set-indexed family of relations `F i` on types `D i`, with `i : I : Type`, such that a relation has P exactly when none of the `F i` embeds into it.

This holds even when P is an arbitrary class-sized property. So every hereditary class of relations is cut out by a small list of excluded configurations.

## How it follows from the hypothesis
1. (`relStr`, `toRelEmb`) A relation `(V, r)` becomes a `binLang`-structure. Any elementary embedding between two such structures gives a relation embedding `r ↪r s`.
2. (`exists_witness`) Assume the result fails for P. Fix a cardinal κ. Take the set-sized family of all relations on subsets of `κ.out` that fail P, and test it as a candidate forbidden family. It cannot be a valid characterization.
   - A relation with P cannot contain one of these, because P is hereditary.
   - So some relation `(V_κ, r_κ)` fails P but contains no failing relation of size ≤ κ. Any failing relation `(W, q)` with `#W ≤ κ` is isomorphic to one on a subset of `κ.out`, via `Equiv.ofInjective` and `RelIso.preimage`.
3. (`hbig`) Each `V_κ` fails P and contains itself, so `κ < #V_κ`.
4. (`card_bound`, `exists_closure_point`) Below any cardinal, the values of `μ ↦ #V_μ` are bounded: a bounded set of cardinals in `Type` is small, and so is its image. Iterating ω times and taking the supremum shows that the closure points `D = {κ | ∀ μ < κ, #V_μ ≤ κ}` are unbounded.
5. (`hS`) The map `κ ↦ relStr V_κ r_κ` is injective on `D`, since sizes separate the members. So its image is not small: otherwise `D` would be bounded, and Cantor's theorem rules that out.
6. Vopěnka's principle gives κ ≠ λ in `D` and an elementary embedding of the κ-th structure into the λ-th, hence `r_κ ↪r r_λ`.
   - If κ < λ, then `#V_κ ≤ λ`, so `V_λ` contains a failing relation of size ≤ λ. That contradicts step 2.
   - If λ < κ, then `#V_κ ≤ #V_λ ≤ κ`. That contradicts step 3.

## Why the hypothesis is needed
Suppose `Type` behaves like `V_κ` with κ the least inaccessible cardinal. Then there is a non-small family of relations `A_α` with no embeddings between distinct members. Let P be "no `A_α` embeds". This P is hereditary.

Suppose a set `{F_i}` characterized P. Each `F_i` fails P, so it contains some `A_{α_i}`. Take `A_β` with β beyond all the `α_i`. It fails P, so it contains some `F_i`, and therefore contains `A_{α_i}`, which contradicts rigidity. So the result is not provable without a large-cardinal assumption.

The argument also needs more than one step: it has to build closure points and use both directions of the trichotomy against the cardinality bounds.

```lean
def Result : Prop :=
  ∀ P : ∀ V : Type, (V → V → Prop) → Prop,
    (∀ (V W : Type) (r : V → V → Prop) (s : W → W → Prop),
      Nonempty (r ↪r s) → P W s → P V r) →
    ∃ (I : Type) (D : I → Type) (F : ∀ i, D i → D i → Prop),
      ∀ (V : Type) (r : V → V → Prop), P V r ↔ ∀ i, ¬ Nonempty (F i ↪r r)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:

**1. Match.** The English matches `Result` and claims nothing extra.
- "Hereditary" in the English is the same condition as in Lean: the property is closed under relation embeddings (`r ↪r s`), which are injective and both preserve and reflect the relation. That is the same as closure under induced substructures.
- The forbidden family is indexed by `I : Type`, so it is set-sized, and the property `P` is allowed to be class-sized. Both claims in the English say exactly this.
- "A set of forbidden substructures" is the right reading of `P V r ↔ ∀ i, ¬ Nonempty (F i ↪r r)`.

**2. Does it rest on the wild part?**
- **The Lean hypothesis is full Vopěnka's principle, not a weaker version.** It requires two distinct members of every non-small class, and that might look weaker, because the members could be isomorphic copies. But a non-small class can contain only set-many structures up to isomorphism only if some single isomorphism type has non-small many copies. Two distinct copies of that type then embed elementarily into each other, so that case is trivially satisfied. So the hypothesis is equivalent to the usual principle.
- **The principle does real work in the proof.** It is applied once, to a non-small class built from cardinal closure points, and both possible orders of the two members are played against cardinality bounds. It is not just instantiated or used for show.
- **The independence argument holds up.** If `Type` behaves like V_κ with κ the least inaccessible, ZFC gives a proper-class rigid family of relations with no embeddings between distinct members. "No member embeds" is then a hereditary property with no set of forbidden substructures. So the result needs a large-cardinal assumption.
- **The step from the hypothesis to `Result` is real.** It is not a restatement or special case of Vopěnka's principle.

**3. Novelty: it is known, essentially folklore.**
- The literature lists, as equivalent to Vopěnka's principle, the statement that every model class closed under substructures can be defined by a universal sentence of L_{∞∞}. For a single binary relation, that is the same as having a set of forbidden induced substructures. A search snippet attributed this to Kennedy and Väänänen, "Logicality and Model Classes" (arXiv:2106.13506), citing an earlier source. I could not open the PDF to check the exact theorem or its citation.
- The argument is also the standard one from Adámek–Rosický, *Locally Presentable and Accessible Categories*, Chapter 6: Vopěnka's principle is equivalent to "every discrete full subcategory of a locally presentable category is small."
- So the Lean proof formalises the forward direction of a known equivalence for a one-binary-relation language. It is a correct formalisation, but not a new result.

**Verdict:** Matches the claim and uses the principle in a real way, but the mathematics is already known. Keep it only as a formalisation, not as a new result.

Searches run: "Vopěnka hereditary forbidden induced subgraphs" (nothing relevant), "Vopěnka closed under subobjects forbidden Adámek Rosický", and "Vopěnka forbidden substructures closed under induced substructures" (this found the L_{∞∞} universal-definability equivalence).

Sources:
- [Kennedy–Väänänen, Logicality and Model Classes, arXiv:2106.13506](https://arxiv.org/pdf/2106.13506)
- [nLab: Vopěnka's principle](https://ncatlab.org/nlab/show/Vop%C4%9Bnka's+principle)
- [Adámek–Rosický, Ch. 6 Vopěnka's Principle](https://www.cambridge.org/core/books/abs/locally-presentable-and-accessible-categories/vopenkas-principle/9ECDBC20E42B8D9951CC02D19B095A68)
- [Bagaria, Vopěnka's Principle: From a Practical Joke to a True Axiom](https://www.cts.cuni.cz/soubory/Dokumenty/Bagaria.pdf)
- [Forbidden graph characterization (Wikipedia)](https://en.wikipedia.org/wiki/Forbidden_graph_characterization)
- [Forbidden induced subgraphs and the Łoś–Tarski theorem, arXiv:2008.00420](https://arxiv.org/pdf/2008.00420)
- [Wikipedia: Vopěnka's principle](https://en.wikipedia.org/wiki/Vop%C4%9Bnka's_principle)
