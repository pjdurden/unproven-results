# Vopenka's principle gives a countably complete nonprincipal ultrafilter

- Hypothesis: #73 Vopenka's principle ([file](../../hypotheses/073-vopenka-s-principle.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [073-vopenka-s-principle-gives-a-countably-complete-nonprincipal-try2.lean](073-vopenka-s-principle-gives-a-countably-complete-nonprincipal-try2.lean)

## Result
Assume Vopenka's principle for structures with one binary relation. Then some type `X` carries a nonprincipal ultrafilter `U` that is countably complete: if every set `s n` in a sequence belongs to `U`, then the intersection `⋂ n, s n` also belongs to `U`. Read set-theoretically, this means a measurable cardinal exists below the size of `Type`.

## How it follows from the hypothesis
1. **Coding.** For each type `X`, build a structure on `Node X` with one binary relation. Its points are:
   - a hub, which is the only point related to itself;
   - numerals `num n`, with a successor relation, and with `num 0` related back to the hub;
   - a point `fn φ` for every `φ : ℕ → ℕ`, related to the numerals that code the pairs in its graph;
   - a point `arr g` for every `g : X → ℕ`;
   - application points `app φ g`, joined to `arr g`, to `fn φ` and to `arr (φ ∘ g)`;
   - a point `pt x` for every `x`, joined to the 0/1 indicator of `{x}`.

   The numerals 1, 2 and 3 tag the `arr`, `app` and `pt` points.
2. **Family.** The structures `fam c = Node c.out` for `c : Cardinal.{0}` form a class that is not set-sized. If it were, some bound `b` would cover the sizes of all the carriers. That fails at `c = succ b`, because `pt` embeds `c.out` into `Node c.out`.
3. **The embedding.** Vopenka's principle gives `c ≠ d` and an elementary embedding `F : Node c.out → Node d.out`. The proof uses only two of its properties: `F` is injective, and it preserves and reflects the relation.
4. **Rigidity.**
   - `F` fixes the hub, because the hub is the only loop.
   - By induction `F` fixes every numeral, using the successor relation and the edge back to the hub.
   - So `F` fixes every `fn φ`, because the numerals coding the graph of `φ` are fixed.
   - The numeral tags make `F` send `arr`, `app` and `pt` points to points of the same kind. Write `J` for its action on functions and `j` for its action on points.
   - The application points give `J (φ ∘ g) = φ ∘ J g` for every `φ`.
   - The `pt` edges show that `J` sends the indicator of `{x}` to the indicator of `{j x}`.
   - `j` is injective because `F` is.
5. **A point outside the image.** If `j` were onto, `c.out` and `d.out` would have the same cardinality, and then `c = d`. So some `y0` lies outside the range of `j`. Put `e g = J g y0`. Then `e (φ ∘ g) = φ (e g)` for every `φ : ℕ → ℕ`, and `e` sends every singleton indicator to 0.
6. **The ultrafilter.** Let `U = {S | e (ind S) = 1}`.
   - **Transfer lemma.** If a relation `Q` holds pointwise between `g` and `h`, then `Q (e g) (e h)`. This uses the pairing `x ↦ Nat.pair (g x) (h x)` and the commuting law from step 5.
   - **Ultrafilter axioms.** The transfer lemma gives each axiom: `univ ∈ U`; `U` is closed under supersets; `U` is closed under finite intersections (through `ind S + 2 * ind T`); and `U` contains each set or its complement. Singletons get the value 0, so `U` is nonprincipal.
   - **Countable completeness.** Given a sequence `s`, set `g x = 0` when `x` is in the intersection, and otherwise `g x = k + 1` for some `k` with `x ∉ s k`. If `e g = 0`, the intersection is in `U`. If `e g = m + 1`, then `s m` is not in `U`.

## Why the hypothesis is needed
A countably complete nonprincipal ultrafilter on a set implies that a measurable cardinal exists. Assume ZFC plus inaccessible cardinals is consistent. Then Lean's type theory has models where `Type` is some `V_κ` with no measurable cardinal below `κ`, for example models built inside `L`. The Result fails in such a model, so it cannot be proved without the hypothesis. The proof uses Vopenka's principle once, in step 3, to get a relation-preserving injection between two different members of the class. Everything after that is a construction inside Lean.

```lean
def Result : Prop :=
  ∃ (X : Type) (U : Ultrafilter X), (∀ x : X, ({x} : Set X) ∉ U) ∧
    ∀ s : ℕ → Set X, (∀ n, s n ∈ U) → (⋂ n, s n) ∈ U
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement says some type X carries a nonprincipal, countably complete ultrafilter. That is exactly what Result says. The extra sentence ("a measurable cardinal exists below the size of Type") is an informal reading, not a stronger claim: if X carries such an ultrafilter, then some measurable cardinal is at most |X|, and X lives in Type. The Lean hypothesis is a faithful version of Vopěnka's principle for one binary relation. "Not Small.{0}" plays the role of "proper class", and the requirement A ≠ B is harmless. I see no sign that the hypothesis is vacuous or inconsistent. It should hold when Type is V_κ for a Vopěnka cardinal κ, since that definition already covers arbitrary families of structures.
- **From the wild part.** Result is not provable on its own: it fails in models where Type is V_κ and there is no measurable cardinal below κ. The hypothesis does real work in the proof. It is used to get a relation-preserving injection between two different members of a class built to be rigid. Result is neither a restatement nor a special case of Vopěnka's principle. So the result does rest on the wild hypothesis.
- **Novelty.** This is a known, standard result. Vopěnka's principle implies measurable cardinals, and in fact extendible ones, a proper class of them. The argument is the classical one. Without a measurable cardinal, the Vopěnka–Pultr–Hedrlín construction gives a rigid proper class of graphs, and Vopěnka's principle is equivalent to there being no such class. The coding with hub, numerals and an "ultrafilter from an element outside the range" is a version of that construction. Adámek and Rosický also show that even the weak Vopěnka principle implies a proper class of measurable cardinals, building on Isbell's result. The real contribution here is the Lean formalization, not new mathematics. It is worth keeping only as a correctly modelled, non-trivial use of the hypothesis, with no novelty value.
- **Search:** "Vopěnka's principle implies measurable cardinals rigid class of graphs no measurable cardinals Adámek Rosický".

Sources:
- [Wikipedia: Vopěnka's principle](https://en.wikipedia.org/wiki/Vop%C4%9Bnka%27s_principle)
- [Adámek–Rosický, CMUC](https://cmuc.karlin.mff.cuni.cz/pdf/cmuc9602/adamek.pdf)
- [Wilson, The Weak Vopěnka Principle for definable classes of structures](https://ar5iv.labs.arxiv.org/html/2012.11202)
- [Bagaria et al., arXiv 1003.4707](https://ar5iv.labs.arxiv.org/html/1003.4707)
