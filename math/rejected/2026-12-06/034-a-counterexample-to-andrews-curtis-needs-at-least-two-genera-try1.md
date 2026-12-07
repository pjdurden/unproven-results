# A counterexample to Andrews-Curtis needs at least two generators

- Hypothesis: #34 Andrews-Curtis conjecture fails ([file](../../hypotheses/034-andrews-curtis-conjecture-fails.md), [Lean](../../formal/H034.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [034-a-counterexample-to-andrews-curtis-needs-at-least-two-genera-try1.lean](034-a-counterexample-to-andrews-curtis-needs-at-least-two-genera-try1.lean)

## Result
If the Andrews-Curtis conjecture fails, some counterexample has at least two generators. More precisely, there is an `n ≥ 2` and a balanced presentation `⟨x₁,…,xₙ ∣ r₁,…,rₙ⟩` of the trivial group that no finite sequence of AC moves turns into `⟨x₁,…,xₙ ∣ x₁,…,xₙ⟩`.

The hypothesis does not rule out a counterexample with 0 or 1 generators. The proof shows that every such presentation is AC-trivial, so any counterexample must have at least two generators.

## How it follows from the hypothesis
1. The hypothesis gives some `n`, relators `r`, a proof that `r` presents the trivial group, and a proof that `r` cannot be AC-reduced to the trivial presentation. The proof splits into the cases `n = 0`, `n = 1` and `n = k+2`.
2. Case `n = 0`. There is only one function on `Fin 0`, so `r` is already the trivial presentation and reflexivity reduces it. This contradicts the hypothesis.
3. Case `n = 1`. Build a homomorphism `φ : F(x) → ℤ` with `x ↦ 1`, and its inverse `ψ : ℤ → F(x)` with `m ↦ x^m`. Checking `ψ ∘ φ = id` on the generator shows `r₀ = x^m`, where `m = φ(r₀)`.
4. `ℤ` is commutative, so `zpowers m` is a normal subgroup, and its preimage under `φ` is normal too. That preimage contains `r₀`, so it contains the normal closure of the relators. By assumption this normal closure is the whole group. So `φ(x) = 1` lies in `zpowers m`, which gives `k·m = 1` for some integer `k`. Hence `m = ±1`.
5. If `m = 1`, then `r` is the trivial presentation. If `m = -1`, a single inversion move reaches it. Either way this contradicts the hypothesis.
6. So `n = k+2 ≥ 2`, and the same `r` is the required counterexample.

## Why the hypothesis is needed
The Result immediately implies the Hypothesis (the converse is proved below). So proving the Result without assumptions would refute the Andrews-Curtis conjecture, which is an open problem. The extra content is the proof that every presentation with 0 or 1 generators is AC-trivial.

```lean
/-- A counterexample to the Andrews–Curtis conjecture with at least two generators. -/
def Result : Prop :=
  ∃ n : ℕ, 2 ≤ n ∧ ∃ r : Fin n → FreeGroup (Fin n),
    PresentsTrivial r ∧ ¬ Relation.ReflTransGen ACStep r (fun i => FreeGroup.of i)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim says there is an n ≥ 2 and a balanced presentation of the trivial group that AC moves can't reduce to the trivial one. That is exactly what Result says, nothing more. The claim also says every presentation with 0 or 1 generators is AC-trivial. That fact is used inside the proof, so it doesn't make the claim say more than Result does.
- **From the wild part.** No. Result is Hypothesis with the cases n = 0 and n = 1 removed. Both cases are trivial:
  - With n = 0 there is only one presentation.
  - With n = 1 the free group is ℤ. A single relator that normally generates it must be x^±1, and that reaches the trivial presentation in at most one inversion move.

  The hypothesis is used only to pull out a counterexample and pass it through unchanged. The two statements are equivalent, and the only new content is a fact everyone already knows. The proof gains nothing from the "wild" assumption that a counterexample exists. Not worth keeping.
- **Novelty.** Folklore. That the one-generator case is trivial is standard: a one-relator presentation of the trivial group on one generator has relator x^±1. In the literature, every candidate counterexample, such as Akbulut–Kirby's AK(3) and the length-13 analysis by Havas and Ramsay, already has at least 2 generators. My search turned up no paper that states the one-generator fact explicitly. It is basic textbook reasoning and was never an open question.
- Searched: "Andrews-Curtis conjecture one generator trivially true counterexample at least two generators".

Sources:
- [Andrews–Curtis conjecture (Wikipedia)](https://Www.wikipedia.org/wiki/Andrews%E2%80%93Curtis_conjecture)
- [arXiv math/0302080](https://arxiv.org/abs/math/0302080)
- [Andrews-Curtis groups, arXiv 2506.23031](https://arxiv.org/pdf/2506.23031)
- [What makes math problems hard for RL: a case study, arXiv 2408.15332](https://arxiv.org/pdf/2408.15332)
- [Myasnikov et al., AC conjecture](https://web.stevens.edu/algebraic/alexeim/Publications/AC%20Conjecture/ac1.pdf)
