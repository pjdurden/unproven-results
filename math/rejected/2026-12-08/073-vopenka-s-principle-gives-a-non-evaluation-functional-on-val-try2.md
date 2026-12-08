# Vopenka's principle gives a non-evaluation functional on ℕ-valued functions (a measurable cardinal)

- Hypothesis: #73 Vopenka's principle ([file](../../hypotheses/073-vopenka-s-principle.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [073-vopenka-s-principle-gives-a-non-evaluation-functional-on-val-try2.lean](073-vopenka-s-principle-gives-a-non-evaluation-functional-on-val-try2.lean)

## Result
There is a set I and a map v from ℕ-valued functions on I to ℕ with two properties:
- v(f ∘ g) = f(v(g)) for every g : I → ℕ and every f : ℕ → ℕ;
- v is not evaluation at any point. For every i ∈ I there is some g with v(g) ≠ g(i).

Such a v gives a nonprincipal countably complete ultrafilter on I: take {X : v(χ_X) = 1}. Every g is constant with value v(g) on a set in that ultrafilter. So the Result is the classical "a measurable cardinal exists" (Ulam), stated with functions in place of ultrafilters.

## How it follows from the hypothesis
1. **The structures.** For each type I, let M(I) be a single-relation structure with four kinds of element:
   - points i ∈ I;
   - naturals n, with loops and successor edges;
   - functions g : I → ℕ, with loops;
   - fibres (g, n).

   The edges are: point i → fibre (g, n) exactly when g i = n; label n → fibre (g, n); fibre (g, n) → g.
2. **The class is not set-sized.** Let S be the class of the structures M(out κ), one for each cardinal κ. If S were small, the cardinalities of its carriers would be bounded by some b. But M(out 2^b) has at least 2^b points, which is more than b.
3. **Applying the hypothesis.** Vopenka gives κ ≠ μ and an elementary embedding j : M(out κ) → M(out μ).
4. **j is an embedding.** Elementarity on the atomic formula and on equality shows that j preserves the relation in both directions and is injective.
5. **j fixes every natural.** The loops and successor edges force each j(n) to be a natural, with j(n+1) = j(n)+1. The formula "only x points to x" forces j(0) = 0.
6. **Functions and fibres.** For each g there is H_g : J → ℕ with j(g) = H_g and j(g, n) = (H_g, n) for every n. Points go to points, by an injective map φ.
7. **Choosing p.** If φ were onto, then |out κ| = |out μ|, so κ = μ and the two structures would be equal. So some point p lies outside the range of φ. Define v(g) = H_g(p).
8. **Naturality.** In M(I), the fibre (g, n) is contained in the fibre (f∘g, f n). Transferring the formula "every non-loop element pointing to x also points to y" gives v(f∘g) = f(v g).
9. **Not an evaluation.** Let g be the indicator of {i}. In M(I), the fibre (g, 1) contains only the point i. Transferring this, v(g) = 1 would force p = j(i), which is impossible. So v(g) ≠ 1 = g(i).

## Why the hypothesis is needed
The Result is equivalent in ZFC to the existence of a nonprincipal countably complete ultrafilter, that is, of a measurable cardinal at most |I|, inside the lowest universe. Lean is consistent with the lowest universe being V_κ for κ the least inaccessible. Below that κ there are no measurable cardinals, and then every such v is evaluation at a point. So the Result cannot be proved without the large-cardinal strength of the hypothesis.

```lean
/-- There is a set `I` and a map `v` from `ℕ`-valued functions on `I` to `ℕ` that commutes
with post-composition by every function `ℕ → ℕ` but is not evaluation at any point of `I`. -/
def Result : Prop :=
  ∃ (I : Type) (v : (I → ℕ) → ℕ),
    (∀ (f : ℕ → ℕ) (g : I → ℕ), v (f ∘ g) = f (v g)) ∧
    ∀ i : I, ∃ g : I → ℕ, v g ≠ g i
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English "Result" section says exactly what the Lean `Result` says: there is a type I and a map v with v(f∘g) = f(v g) for all f : ℕ→ℕ, and for each i there is a g with v g ≠ g i. The added remarks are correct. Constant f gives v(const c) = c. Idempotents onto {0,1} give v(χ_X) ∈ {0,1}. Coding a pair of sets as g = 2χ_X + χ_Y shows that U = {X : v(χ_X) = 1} is closed under intersection. Pulling back along a countable partition gives countable completeness. If U were the principal ultrafilter at i, we would get v g = g i, so U is nonprincipal. The Result is therefore equivalent to "some measurable cardinal ≤ |I| exists in Type 0". The English does not claim more than Lean states.
- **FROM_WILD.** The Result is not provable in ZFC, and Lean without extra axioms is consistent with Type 0 having no measurable cardinals (for example, Type 0 as V_κ with κ the least inaccessible). So any proof must use large-cardinal strength, and the proof gets it from Vopěnka's principle. The use is real: it builds a non-small class M(I), takes an elementary embedding between two distinct members, and reads v off a point outside the embedding's range. That is the usual way to get a measurable from an embedding, not an instantiated or decorative use. The modelling is sound. A class of isomorphic copies satisfies the Lean hypothesis trivially, but the same is true of VP in ZFC, so the encoding does not weaken it. Caveat: the result is a very weak consequence of VP. VP gives extendible, and so supercompact, cardinals, while this is just "one measurable exists". It rests on the wild part, but it is a long way down from it.
- **NOVELTY: KNOWN on both counts.**
  - VP ⇒ extendibles ⇒ measurables is standard. Even the Weak Vopěnka Principle gives a proper class of measurables (Adámek–Rosický).
  - The functional form is classical: "{ℕ} is dense in Set^op iff there are no measurable cardinals", the Isbell / Trnková–Blass line of results. A natural v that is not an evaluation is exactly a witness that this density fails.
  - Nothing new here beyond the Lean formalization. Worth keeping only as a sanity check that the VP encoding has teeth, not as a result.

Sources:
- [Vopěnka's principle – Wikipedia](https://en.wikipedia.org/wiki/Vop%C4%9Bnka%27s_principle)
- [Set theory for category theory (arXiv 0810.1279)](https://arxiv.org/pdf/0810.1279)
- [The Landscape of Large Cardinals (arXiv 2205.01787)](https://arxiv.org/pdf/2205.01787)
- [nLab: measurable cardinal](https://ncatlab.org/nlab/show/measurable+cardinal)
- [nLab: codensity monad](https://ncatlab.org/nlab/show/codensity+monad)
- [The factorization of the Giry monad (arXiv 1707.00488)](https://arxiv.org/pdf/1707.00488)
