# A failure of Andrews–Curtis must happen with at least two generators

- Hypothesis: #34 Andrews-Curtis conjecture fails ([file](../../hypotheses/034-andrews-curtis-conjecture-fails.md), [Lean](../../formal/H034.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [034-a-failure-of-andrews-curtis-must-happen-with-at-least-two-ge-try1.lean](034-a-failure-of-andrews-curtis-must-happen-with-at-least-two-ge-try1.lean)

## Result

Assume some balanced presentation of the trivial group cannot be turned into the trivial presentation by Andrews–Curtis moves. Then such a presentation exists with **at least two** generators. In other words, ranks 0 and 1 can never produce a counterexample, so any witness to the failure lives in rank n ≥ 2.

## How it follows from the hypothesis

1. **Rank 0 never fails.** With no generators there is only one family of relators, the empty one. It already equals the trivial presentation, so it is reachable with zero moves (`reach_zero`).
2. **Two maps for rank 1.** Let φ be the map from the free group on one generator x onto Multiplicative ℤ that sends x to 1. Let ψ be the map back that sends k to x^k. Two homomorphisms out of a free group are equal when they agree on the generators, so ψ ∘ φ = id (`psi_phi`).
3. **Every element is a power of x.** From step 2, each element g equals x^(φ g) (`fin1_eq`). So the free group of rank 1 is commutative (`fin1_comm`).
4. **The normal closure is just the powers of the relator.** Take a rank-1 relator w with normal closure equal to the whole group. Because the group is commutative, the subgroup of powers of w is normal and contains w. So it contains the normal closure, which means it contains x: there is m with w^m = x.
5. **The relator is x or x⁻¹.** Apply φ to w^m = x and read the result in ℤ: φ(w)·m = 1. So φ(w) = ±1, and by step 3, w = x or w = x⁻¹.
6. **Rank 1 never fails.** If w = x, the presentation is already trivial. If w = x⁻¹, one inversion move makes it trivial (`reach_one`).
7. **Conclusion.** The hypothesis gives a non-reducible presentation of some rank n. By steps 1 and 6, n is neither 0 nor 1, so n ≥ 2.

## Why the hypothesis is needed

The result says that a non-reducible balanced presentation of the trivial group exists. That is the open question itself, now with a rank restriction added. Nothing in Mathlib or elementary group theory produces such a presentation. The only source of one is the hypothesis, and the argument above then moves it into rank ≥ 2. The converse is immediate (`reverse` below), so the Result is equivalent to the Hypothesis, and proving it outright would settle the Andrews–Curtis conjecture.

```lean
def Result : Prop :=
  ∃ n : ℕ, 2 ≤ n ∧ ∃ r : Fin n → FreeGroup (Fin n),
    PresentsTrivial r ∧ ¬ Relation.ReflTransGen ACStep r (fun i => FreeGroup.of i)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** Result says there is some n ≥ 2 with a balanced presentation of the trivial group that AC moves cannot reduce. The detailed English says the same: "such a presentation exists with at least two generators." The title, "must happen with at least two generators," could be read as saying every counterexample has rank ≥ 2. That is a little stronger than the existential statement, but it matches the content. One small point: the AC moves include conjugation by any element of the free group, which is the standard definition, so there is no modelling problem.
- **FROM_WILD: NO.** The Result is the Hypothesis with a rank bound added, and the write-up itself says the two are equivalent (`reverse`). The only real work is showing that ranks 0 and 1 are AC-trivial. That is elementary: in rank 1 the free group is ℤ, and a single relator that normally generates it must be x or x⁻¹. So the Result just restates the open conjecture and adds a trivial refinement. The hypothesis is used by passing its witness straight through. Nothing new is derived from the wild assumption.
- **NOVELTY: KNOWN.** It is standard folklore that AC holds trivially in rank ≤ 1. That is why the literature looks for counterexamples starting at rank 2, for example the Akbulut–Kirby family AK(n) and the Miller–Schupp presentations. My search turned up no paper that states the rank-1 fact on its own, but the field takes it for granted.
- **Verdict:** Not worth keeping. It is a tautological restatement of the conjecture plus a trivial rank-0/1 lemma.

Sources:
- [Balanced presentations of the trivial group on two generators and the Andrews–Curtis conjecture (math/0304305)](https://arxiv.org/pdf/math/0304305)
- [Stable AC trivialization of AK(3) revisited (2501.18601)](https://arxiv.org/pdf/2501.18601)
- [Conjugacy search problem and the Andrews–Curtis conjecture (1609.00325)](https://arxiv.org/pdf/1609.00325)
- [Fake surfaces for some potential Andrews–Curtis counterexamples](https://arxiv.org/pdf/2611.31420)
- [Wikipedia: Andrews–Curtis conjecture](https://en.wikipedia.org/wiki/Andrews%E2%80%93Curtis_conjecture)
