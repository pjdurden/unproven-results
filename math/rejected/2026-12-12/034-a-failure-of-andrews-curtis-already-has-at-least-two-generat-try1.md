# A failure of Andrews-Curtis already has at least two generators and infinitely many counterexamples

- Hypothesis: #34 Andrews-Curtis conjecture fails ([file](../../hypotheses/034-andrews-curtis-conjecture-fails.md), [Lean](../../formal/H034.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [034-a-failure-of-andrews-curtis-already-has-at-least-two-generat-try1.lean](034-a-failure-of-andrews-curtis-already-has-at-least-two-generat-try1.lean)

## Result
Suppose the Andrews-Curtis conjecture fails. Then there is some `n ≥ 2` with infinitely many distinct balanced presentations of the trivial group on `n` generators that cannot be reduced to the trivial presentation by AC moves.

## How it follows from the hypothesis
1. Take a counterexample `r` on `n` generators. If `n = 0`, there is only one relator tuple, and it is the trivial presentation itself. So `n ≠ 0`.
2. If `n = 1`, every element of `F(x)` has the form `x^k` (induction on the free group). The cyclic subgroup `⟨x^k⟩` is normal because powers of `x` commute. So the normal closure of `{x^k}` lies inside `⟨x^k⟩`, and `x = x^{kj}` for some `j`. The exponent-sum homomorphism `F → ℤ` sends this to `kj = 1`, so `k = ±1`. In either case `r` is AC-trivial: by reflexivity if `k = 1`, and by one inversion if `k = -1`. This contradicts the choice of `r`, so `n ≥ 2`.
3. Let `σ : F_n → ℤ` be the exponent-sum map. If `σ(r_i) = 0` for every `i`, then the normal closure of the relators lies in `ker σ`. That is impossible, because `σ(x_0) = 1`. So some `r_i` has `σ(r_i) ≠ 0`.
4. Pick `j ≠ i`, which exists since `n ≥ 2`. Let `s_k` be `r` with `r_j` replaced by `r_j r_i^k`. Then `s_{k+1}` is obtained from `s_k` by one AC multiplication move, so `r` reaches every `s_k` by AC moves.
5. Each `s_k` presents the trivial group, because `r_j = (r_j r_i^k)(r_i^k)⁻¹` lies in the normal closure of the `s_k`. No `s_k` reaches the trivial presentation, because otherwise `r` would reach it by transitivity.
6. The map `k ↦ s_k` is injective: `s_a = s_b` gives `r_i^a = r_i^b`, and applying `σ` gives `a σ(r_i) = b σ(r_i)`, hence `a = b`. So the set of counterexamples on `n` generators is infinite.

## Why the hypothesis is needed
Without a counterexample, the set in `Result` is empty for every `n`, so `Result` is exactly as hard as finding a counterexample. Conversely, `Result` immediately gives one (`reverse`). `Result` is therefore equivalent to the open Andrews-Curtis failure. The content of the derivation is that failure forces at least two generators and an infinite family of counterexamples on the same number of generators.

```lean
/-- `r` is a balanced presentation of the trivial group not AC-reducible to the trivial one. -/
def IsACCounterexample {n : ℕ} (r : Fin n → FreeGroup (Fin n)) : Prop :=
  PresentsTrivial r ∧ ¬ Relation.ReflTransGen ACStep r (fun i => FreeGroup.of i)

def Result : Prop :=
  ∃ n : ℕ, 2 ≤ n ∧ Set.Infinite {r : Fin n → FreeGroup (Fin n) | IsACCounterexample r}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The "## Result" paragraph says exactly what `Result` says: there is an n ≥ 2 with infinitely many AC-counterexamples on n generators. The one-line headline, "a failure … already has at least two generators", could be read as saying that every counterexample has n ≥ 2. That is true, but `Result` doesn't state it. The body text is precise, so I'm treating the headline as loose wording rather than a mismatch.
- **FROM_WILD: NO.** The submission itself says that `Result` is equivalent to `Hypothesis` (take one element of the infinite set to go back). So this is a restatement with folklore padding:
  - **n ≥ 2:** AC holds trivially for n = 0 and n = 1. On one generator the only relator that normally generates F(x) is x^{±1}. This is standard and is why everyone works with n ≥ 2.
  - **Infinitely many:** one counterexample gives infinitely many. Any counterexample's AC-class is infinite (keep multiplying r_j by r_i), and AC-triviality depends only on the AC-class.

  The proof uses the hypothesis only to get one counterexample. Everything after that is elementary and needs no input from AC theory. The wild part isn't being used to reach any new consequence.
- **NOVELTY: KNOWN.** I didn't find a paper that states this as a lemma. But it is the standard setup of the field. Papers speak of a counterexample "up to AC-equivalence" because AC-classes are infinite, and the trivial n = 1 case is why the problem starts at n = 2. Example: Havas–Ramsay show that one length-13 presentation is the only possible counterexample of that length up to AC-equivalence (cited in arXiv:2408.15332). Search: "Andrews-Curtis conjecture counterexample implies infinitely many counterexamples AC-equivalence class one generator trivial" gave only background (Myasnikov–Myasnikov–Shpilrain; Akbulut–Kirby AK(n) papers). No source treats the claim as new.
- **Verdict:** not worth keeping. It is the hypothesis restated with an n ≥ 2 bound and an infinite set, and both facts are trivial.

Sources:
- [arXiv math/0302080 (Myasnikov–Myasnikov–Shpilrain, AC conjecture)](https://arxiv.org/abs/math/0302080)
- [arXiv 2408.15332 (RL case study, AC background, Havas–Ramsay)](https://arxiv.org/pdf/2408.15332)
- [arXiv 2501.18601 (stable AC-trivialization of AK(3))](https://arxiv.org/pdf/2501.18601)
- [arXiv 2506.23031 (Andrews-Curtis groups)](https://arxiv.org/pdf/2506.23031)
- [Stevens AC conjecture paper](https://web.stevens.edu/algebraic/alexeim/Publications/AC%20Conjecture/ac1.pdf)
- [Wikipedia: Andrews–Curtis conjecture](https://en.wikipedia.org/wiki/Andrews%E2%80%93Curtis_conjecture)
