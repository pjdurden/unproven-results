# Every knot invariant is a function of the Vassiliev invariants

- Hypothesis: #50 Vassiliev invariants classify knots ([file](../../hypotheses/050-vassiliev-invariants-classify-knots.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [050-every-knot-invariant-is-a-function-of-the-vassiliev-invarian-try1.lean](050-every-knot-invariant-is-a-function-of-the-vassiliev-invarian-try1.lean)

## Result
Take any invariant of oriented knots in the 3-sphere, with values of any kind: a number, a polynomial, a group up to isomorphism, a set. Then there is a single function g with the following property. For every knot K, the invariant's value on K equals g applied to the list of values that all rational finite type invariants take on K. So the Jones polynomial, the genus, the knot group and every other invariant can be computed from the Vassiliev invariants alone. The converse also holds, which makes Result equivalent to the hypothesis.

## How it follows from the hypothesis
1. Let `VassilievInv` be the type of rational knot invariants that are of finite type for some order. Each knot word p has an evaluation vector `fun v => v p`.
2. For an isotopy invariant f with values in α, define g on any vector x like this. If some knot word p' has evaluation vector x, g picks one such p' by choice and returns f p'. Otherwise g returns f of the trivial one-strand braid.
3. Take a knot word p. Its own evaluation vector is realized by p, so g of that vector is f of the chosen p'. The chosen p' is a knot word whose evaluation vector equals that of p.
4. Equal evaluation vectors mean every finite type invariant agrees on p' and p. The hypothesis then gives that p' and p are isotopic.
5. f is an isotopy invariant, so f p' = f p. This proves f p = g (eval p).
6. Converse: apply Result to the set-valued invariant p ↦ {y | y isotopic to p}. This is an invariant because isotopy is an equivalence relation. If p and q have the same Vassiliev invariants, then their isotopy classes are g of the same vector, so they are equal. Since q lies in its own class, q is isotopic to p. This gives back the hypothesis.

## Why the hypothesis is needed
Result applied to the complete invariant "isotopy class" gives back the full hypothesis (step 6). Proving Result outright would therefore settle the open problem. In particular it would show that finite type invariants detect the unknot, which is not known. Step 4 is the only place where knots with the same Vassiliev data are shown to be isotopic, and the hypothesis is used there.

```lean
/-- The Vassiliev invariants: rational knot invariants of finite type of some order. -/
abbrev VassilievInv : Type :=
  {v : ℕ × BWord → ℚ // IsKnotInvariant v ∧ ∃ m : ℕ, IsFiniteType v m}

/-- Every knot invariant, with values in any type, factors through the values of the
Vassiliev invariants. -/
def Result : Prop :=
  ∀ (α : Type) (f : ℕ × BWord → α),
    (∀ p q, IsKnotWord p → IsKnotWord q → Isotopic p q → f p = f q) →
    ∃ g : (VassilievInv → ℚ) → α, ∀ p, IsKnotWord p → f p = g (fun v => v.1 p)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: Not worth keeping. The Result is the hypothesis said in a different way.

**Match.** The English says the same thing as Result. Result takes any invariant f with values in any α : Type, looks only at knot words, and says f is g applied to the vector of all rational finite type invariants. The English also says the converse holds. That is an extra claim, but it is true and it is argued in step 6. One small point: "a group up to isomorphism" fits only if the classes are placed in Type 0, which is a nitpick.

**From wild.** Result and the Hypothesis are logically equivalent, and the write-up says so itself (step 6). To get Result from the Hypothesis you only need the textbook fact that a map separates points exactly when every function on the domain factors through it: pick a preimage by choice, then apply the hypothesis. To get the Hypothesis back, apply Result to the invariant "isotopy class of p". So this is a restatement, not a consequence. The hypothesis is used once, directly, in step 4. Nothing new is learned beyond "Vassiliev invariants separate knots".

**Novelty.** "Vassiliev invariants separate knots" is the standard form of the open conjecture. Saying that separating points is the same as every invariant factoring through them is folklore. Bar-Natan's survey asks a related, stronger question: can arbitrary invariants be approximated by Vassiliev invariants? Result is weaker than that because g has no regularity requirement. No source treats this factoring version as a separate result, but it is the conjecture under another name. I ran one web search and did not check whether anything newer settles the conjecture.

Sources:
- [Wikipedia: Finite type invariant](https://en.wikipedia.org/wiki/Finite_type_invariant)
- [Bar-Natan, On the Vassiliev knot invariants](https://www.math.utoronto.ca/drorbn/papers/OnVassiliev/OnVassiliev.pdf)
- [Chmutov–Duzhin, Finite Type Invariants (arXiv math/0408182)](https://ar5iv.arxiv.org/html/math/0408182)
- [Configuration space integrals and the topology of knot and link spaces (arXiv 1310.7224)](https://arxiv.org/pdf/1310.7224)
- [Koster, bachelor thesis (2020)](https://fse.studenttheses.ub.rug.nl/22881/1/bMATH_2020_KosterOL.pdf)
