# If Andrews-Curtis fails, it fails in rank at least 2, with counterexamples of unbounded exponent sum

- Hypothesis: #34 Andrews-Curtis conjecture fails ([file](../../hypotheses/034-andrews-curtis-conjecture-fails.md), [Lean](../../formal/H034.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [034-if-andrews-curtis-fails-it-fails-in-rank-at-least-2-with-cou-try2.lean](034-if-andrews-curtis-fails-it-fails-in-rank-at-least-2-with-cou-try2.lean)

## Result
Suppose the Andrews-Curtis conjecture fails. Then there is a rank n ≥ 2 and a fixed relator slot i with the following property. For every N there is a balanced presentation of the trivial group on n generators that Andrews-Curtis moves cannot reduce to the trivial presentation, and whose i-th relator has exponent sum at least N in absolute value. The exponent sum of a word is the total of its generator exponents.

So one counterexample gives infinitely many counterexamples in the same rank, and an abelian invariant that grows without bound tells them apart.

## How it follows from the hypothesis
1. **Exponent sum.** Define the exponent-sum homomorphism σ from the free group to ℤ, sending every generator to 1. It adds over products and scales over powers, and σ(xᵢ) = 1.
2. **Rank 0 has no counterexample.** With no generators there is only one relator list, and it is the trivial presentation.
3. **Rank 1 has no counterexample.** On one generator x, every word w equals x^σ(w), because the homomorphism w ↦ x^σ(w) is the identity on generators. The words whose σ is a multiple of σ(r₀) form a normal subgroup, since they are the preimage of a subgroup of ℤ. This subgroup contains the normal closure of r₀, which is the whole group, so it contains x. Then m·σ(r₀) = 1 for some m, so σ(r₀) = ±1. That makes r₀ either x or x⁻¹, which is the trivial presentation or one inversion away from it. So the counterexample from the hypothesis has rank n ≥ 2.
4. **Some relator has nonzero exponent sum.** If every relator had σ = 0, the normal closure of the relators would lie in the kernel of σ. But that normal closure is the whole group, and σ(x₀) = 1.
5. **Pick two slots.** Let j be a slot with σ(r_j) ≠ 0. Since n ≥ 2, pick another slot i ≠ j.
6. **Reachable presentations.** For every k, applying the move "multiply r_i by r_j" k times turns r into the list s_k, which is r with r_i replaced by r_i·r_j^k. The proof is by induction on k.
7. **s_k still presents the trivial group.** Every r_m lies in the normal closure of s_k, since r_i = (s_k)_i·((s_k)_j^k)⁻¹. So that normal closure is the whole group.
8. **s_k is still a counterexample.** If s_k could be reduced to the trivial presentation, chaining that reduction after step 6 would reduce r, which is impossible.
9. **The exponent sum is unbounded.** σ((s_k)_i) = σ(r_i) + k·σ(r_j), with |σ(r_j)| ≥ 1. Take k = N + |σ(r_i)| and split on the sign of σ(r_j).

## Why the hypothesis is needed
The Result produces explicit presentations of the trivial group that Andrews-Curtis moves cannot reduce to the trivial presentation. So it implies the hypothesis (the `reverse` theorem below), and proving it outright would settle an open conjecture. In the forward direction the hypothesis supplies the one irreducible presentation. The rest of the argument rules out ranks 0 and 1 and turns that one counterexample into an infinite family in a single rank, separated by an invariant that grows without bound.

```lean
/-- Exponent sum homomorphism: every generator goes to `1 ∈ ℤ` (written multiplicatively). -/
def expSumHom (n : ℕ) : FreeGroup (Fin n) →* Multiplicative ℤ :=
  FreeGroup.lift (fun _ => Multiplicative.ofAdd (1 : ℤ))

/-- The exponent sum of a word: the total of all its generator exponents. -/
def expSum {n : ℕ} (w : FreeGroup (Fin n)) : ℤ := Multiplicative.toAdd (expSumHom n w)

/-- In some rank `n ≥ 2` there are Andrews–Curtis counterexamples whose `i`-th relator has
arbitrarily large exponent sum in absolute value. -/
def Result : Prop :=
  ∃ n : ℕ, 2 ≤ n ∧ ∃ i : Fin n, ∀ N : ℕ, ∃ r : Fin n → FreeGroup (Fin n),
    PresentsTrivial r ∧ ¬ Relation.ReflTransGen ACStep r (fun i => FreeGroup.of i) ∧
    (N : ℤ) ≤ |expSum (r i)|
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement says what `Result` says: there is a rank n ≥ 2 and a fixed slot i such that, for every N, some counterexample presents the trivial group, is not AC-reducible, and has |expSum(r i)| ≥ N. The line "an abelian invariant tells them apart" is commentary and adds no claim.
- **From the wild part: no.** The hypothesis is used only to supply one counterexample, and everything after that is routine:
  - Rank 0 is trivially excluded.
  - Rank 1 is excluded by a standard fact: in the free group on one generator, the only relators whose normal closure is the whole group are x and x⁻¹.
  - The infinite family comes from repeatedly multiplying r_i by r_j. Any presentation reached by AC moves from a counterexample is again a counterexample, because reachability is transitive. This is the textbook fact that AC-equivalence classes are closed under AC moves.
  - The exponent sum growing is just linearity of a homomorphism to ℤ.
  - The `reverse` direction shows that `Result` is equivalent to the hypothesis. So it is a restatement of the hypothesis padded with folklore, not a new consequence of it. No new mathematics depends on the conjecture failing.
- **Novelty.** It is folklore. The search found nothing stating this exact packaging. But the ingredients are standard: rank 1 is trivial, and potential counterexamples come in infinite AC-classes and families such as the Akbulut–Kirby AK(n) series and the Miller–Schupp series. The literature works with these families routinely.
- Search: "Andrews-Curtis conjecture counterexample rank one trivial AC-equivalence class infinite potential counterexamples".
- Verdict: not worth keeping.

Sources:
- [Myasnikov & Myasnikov, arXiv math/0302080](https://arxiv.org/abs/math/0302080)
- [Balanced presentations of the trivial group on two generators and the AC conjecture, arXiv math/0304305](https://arxiv.org/pdf/math/0304305)
- [arXiv 2408.15332 (AK series / Miller–Schupp)](https://arxiv.org/html/2408.15332v2)
- [Morse theory for group presentations, arXiv 1912.00115](https://arxiv.org/pdf/1912.00115)
- [Wikipedia: Andrews–Curtis conjecture](https://en.wikipedia.org/wiki/Andrews%E2%80%93Curtis_conjecture)
