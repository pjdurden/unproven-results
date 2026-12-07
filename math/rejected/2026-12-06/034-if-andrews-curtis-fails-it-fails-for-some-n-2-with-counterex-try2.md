# If Andrews-Curtis fails, it fails for some n ≥ 2 with counterexamples of unbounded exponent sum

- Hypothesis: #34 Andrews-Curtis conjecture fails ([file](../../hypotheses/034-andrews-curtis-conjecture-fails.md), [Lean](../../formal/H034.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [034-if-andrews-curtis-fails-it-fails-for-some-n-2-with-counterex-try2.lean](034-if-andrews-curtis-fails-it-fails-for-some-n-2-with-counterex-try2.lean)

## Result
Assume the Andrews-Curtis conjecture fails. Then there is some n ≥ 2 with the following property. For every bound N, there is a balanced presentation of the trivial group on n generators such that:
- no sequence of AC moves turns it into the trivial presentation, and
- one of its relators has total exponent sum at least N in absolute value. The total exponent sum adds up the exponents of all the letters in the word.

The word length of a relator is at least the absolute value of its exponent sum. So for this fixed n there are infinitely many counterexamples, and their relators have unbounded length.

## How it follows from the hypothesis
1. **Normal closure is kept (`pt_mul`).** Take relators r and replace r_i by r_i·r_j for some i ≠ j. The new tuple still normally generates the free group, because r_i = (r_i r_j)·r_j⁻¹.
2. **Repeating the move (`iter_eq`, `reach`).** For every k, the tuple r[i := r_i r_j^k] is reached from r by k multiplication moves, and it still presents the trivial group. This is an induction on k.
3. **Counterexamples propagate forward.** Suppose s can be reached from r and s reduces to the trivial presentation. Joining the two paths reduces r as well. So every presentation reachable from a counterexample is also a counterexample.
4. **One generator is never a counterexample (`expSum_one_inj`, `one_gen`).** For n = 1:
   - Send the generator to 1 in ℤ. This map has a left inverse k ↦ x^k, so it is injective and the free group on one generator is commutative.
   - Because the group is commutative, the cyclic subgroup ⟨w⟩ is normal. So it contains the normal closure of {w}, which is the whole group by assumption.
   - Then x = w^k for some k. Comparing exponent sums gives k·e(w) = 1, so w = x or w = x⁻¹.
   - In the first case the presentation is already trivial. In the second, one inversion move makes it trivial.
5. **Zero generators.** For n = 0 there is only one presentation, and it is already trivial. Together with step 4 this gives n ≥ 2.
6. **A relator with nonzero exponent sum (`big`).** Let e be the total exponent sum map to ℤ. If e(r_j) = 0 for every j, the normal closure would lie inside the kernel of e. But e(x₁) = 1, so some relator r_j has e(r_j) = m ≠ 0. Since n ≥ 2, pick an index i ≠ j.
7. **The bound.** Apply step 2 with k ≥ N + |e(r_i)|. The new relator has exponent sum e(r_i) + k·m. Since |m| ≥ 1, its absolute value is at least N (`int_bound`). By steps 2 and 3, this presentation is a counterexample.

## Why the hypothesis is needed
Result asks for actual counterexample presentations, so taking N = 0 gives back the Hypothesis exactly (`reverse`). Without assuming a counterexample exists, there is nothing to work with. All the moves used in the proof only produce more presentations in the same AC class as the given counterexample.

```lean
/-- Total exponent sum of a word in the free group: every generator is sent to `1 : ℤ`. -/
def expSum (n : ℕ) : FreeGroup (Fin n) →* Multiplicative ℤ :=
  FreeGroup.lift (fun _ => Multiplicative.ofAdd (1 : ℤ))

/-- For some `n ≥ 2`, AC counterexamples on `n` generators exist with a relator of
arbitrarily large absolute exponent sum (hence infinitely many, of unbounded length). -/
def Result : Prop :=
  ∃ n : ℕ, 2 ≤ n ∧ ∀ N : ℕ, ∃ r : Fin n → FreeGroup (Fin n),
    PresentsTrivial r ∧ ¬ Relation.ReflTransGen ACStep r (fun i => FreeGroup.of i) ∧
    ∃ i, (N : ℤ) ≤ |Multiplicative.toAdd (expSum n (r i))|
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches Result. It fixes one n ≥ 2. For each N it gives an n-generator presentation of the trivial group that is not AC-trivializable and has a relator whose exponent sum has absolute value at least N. "Infinitely many, unbounded length" follows directly from that and doesn't add anything new. Two quirks in the Lean model don't matter: the swap move allows i = j, which is just the identity, and conjugation by any g is allowed.
- **From wild: NO.** Result and Hypothesis say the same thing. Result gives Hypothesis by taking N = 0 (the proof's `reverse`). Hypothesis gives Result by a routine step. The hypothesis is only used to supply one counterexample. After that, everything is basic AC bookkeeping, all inside that counterexample's AC class:
  - AC moves keep the normal closure, and every presentation reachable from a counterexample is also a counterexample.
  - Repeating r_i ↦ r_i·r_j makes the exponent sum grow.
  - n = 0 and n = 1 can't be counterexamples, so n ≥ 2.
  
  None of this adds anything about why AC might fail. It only says that an AC class is infinite and that the conjecture is trivial for n ≤ 1. So the result just restates the hypothesis, which falls under the rule to answer NO.
- **Novelty: KNOWN as folklore.** One search ("Andrews-Curtis conjecture counterexample infinitely many AC-equivalent presentations n=1") found no paper stating this exact lemma, so this rating rests on my judgment, not a source. Still, I think the pieces are standard:
  - Any counterexample's AC class is infinite and contains relators of unbounded length. That is immediate from the moves.
  - The n = 1 case is trivial: Z is abelian, so the relator has to be x^{±1}.
  - Known candidate counterexamples, such as AK(n) and the Miasnikov–Myasnikov two-generator lists, all have n ≥ 2. Work in this area routinely treats the AC class of a candidate as infinite and explores it by search.
  
  Sources found: [Myasnikov et al., arXiv math/0302080](https://arxiv.org/pdf/math/0302080) ([ar5iv](https://ar5iv.labs.arxiv.org/html/math/0302080)); [Miasnikov, arXiv math/0304305](https://arxiv.org/pdf/math/0304305) (two-generator presentations with total relator length ≤ 12 are AC-trivial); [arXiv 2408.15332](https://arxiv.org/pdf/2408.15332) (RL search over AC classes, AK(2) trivial); [arXiv 2501.18601](https://arxiv.org/html/2501.18601v1); [arXiv 2506.23031](https://arxiv.org/pdf/2506.23031); [arXiv 1609.00325](https://arxiv.org/pdf/1609.00325); [Stevens AC notes](https://web.stevens.edu/algebraic/alexeim/Publications/AC%20Conjecture/ac1.pdf).
- **Verdict:** Not worth keeping. It is a trivially equivalent restatement of the hypothesis.
