# Countably many finite type invariants separate all knots

- Hypothesis: #50 Vassiliev invariants classify knots ([file](../../hypotheses/050-vassiliev-invariants-classify-knots.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [050-countably-many-finite-type-invariants-separate-all-knots-try1.lean](050-countably-many-finite-type-invariants-separate-all-knots-try1.lean)

## Result
There is a sequence f_0, f_1, f_2, ... of rational knot invariants such that:
- each f_k is a Vassiliev invariant of some finite order;
- any two knots (given as braid closures) on which every f_k takes the same value are isotopic.

So one countable list of finite type invariants is a complete system of knot invariants.

## How it follows from the hypothesis
1. The zero function is a knot invariant. It is also of finite type of order 0, because every term in the alternating sum is zero.
2. For each pair d = (p, q) of braid words, define `sep d` as follows. If some finite type knot invariant takes different values on p and q, then `sep d` is one such invariant, picked by choice. Otherwise `sep d` is the zero invariant. Either way, `sep d` is a finite type knot invariant.
3. The type of pairs of braid words is countable and nonempty, so some map e from ℕ onto it exists. Set f_k = sep (e k).
4. Take knots p and q on which all f_k agree, and suppose they are not isotopic. By the contrapositive of the hypothesis, some finite type knot invariant tells p and q apart. Choose k with e k = (p, q). By step 2, f_k = sep (p, q) takes different values on p and q. This contradicts the assumption that all f_k agree.
5. The converse also holds. If such a sequence exists, then knots on which all finite type invariants agree are isotopic. So the Result is equivalent to the Hypothesis.

## Why the hypothesis is needed
Step 4 needs a finite type invariant that separates every pair of non-isotopic knots. That separation property is exactly the open conjecture. It is not even known when one of the two knots is the unknot. The reverse direction shows the Result is as strong as the Hypothesis, so it cannot be proved without it.

```lean
def Result : Prop :=
  ∃ f : ℕ → (ℕ × BWord → ℚ),
    (∀ k, IsKnotInvariant (f k) ∧ ∃ m, IsFiniteType (f k) m) ∧
    ∀ p q, IsKnotWord p → IsKnotWord q → (∀ k, f k p = f k q) → Isotopic p q
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: Not worth keeping. The Result is the Hypothesis restated with a countability trick, so it adds nothing to the open conjecture.

- **MATCH.** The English claim says the same thing as `Result` and nothing more. It promises a sequence f_k. Each f_k is a rational knot invariant (`IsKnotInvariant`) of some finite order (`∃ m, IsFiniteType`). Agreement on every f_k implies `Isotopic`.
- **FROM_WILD.** The derivation does use the hypothesis, but only to get the hypothesis back in another form. The proof sketch says so itself in step 5: Result ⇔ Hypothesis. Going from "all finite type invariants" to "a countable list" is easy. You either pick one separating invariant per pair of braid words, which is countably many pairs (the Lean proof's choice construction). Or you use the standard fact that the order-≤m invariants form a finite-dimensional space for each m, which gives a countable basis. Neither step needs anything new. The rules say to answer NO when the result is a restatement, and that applies here.
- **NOVELTY.** "Vassiliev invariants separate knots" is the open problem itself. Whether you use all of them or a countable basis makes no difference, because the order-n spaces are finite-dimensional and form an increasing filtration V_0 ⊂ V_1 ⊂ … (standard). Ohyama (1995) shows that for any fixed order, infinitely many knots share all invariants up to that order. So a separating list has to be infinite, but countable is enough, and that is folklore.
- **Modelling.** The braid/Markov encoding and the alternating-sum definition of finite type look reasonable. They play no part in the reduction anyway.

Searches: one standard search, "space of Vassiliev invariants of order n finite dimensional countable basis separate knots".

Sources:
- [Wikipedia: Finite type invariant](https://en.wikipedia.org/wiki/Finite_type_invariant)
- [Ohyama, Vassiliev invariants and similarity of knots (PAMS 1995)](https://www.ams.org/proc/1995-123-01/S0002-9939-1995-1234630-2/)
- [Introduction to Vassiliev Knot Invariants (arXiv:1103.5628)](https://arxiv.org/pdf/1103.5628)
- [nLab: Vassiliev invariant](https://ncatlab.org/nlab/show/Vassiliev+finite+type+invariants)
