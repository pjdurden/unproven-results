# The Andrews-Curtis conjecture would fail with at least two generators

- Hypothesis: #34 Andrews-Curtis conjecture fails ([file](../../hypotheses/034-andrews-curtis-conjecture-fails.md), [Lean](../../formal/H034.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [034-the-andrews-curtis-conjecture-would-fail-with-at-least-two-g-try1.lean](034-the-andrews-curtis-conjecture-would-fail-with-at-least-two-g-try1.lean)

## Result
Suppose the Andrews-Curtis conjecture fails. Then it fails with at least 2 generators. That is, there are an `n ≥ 2` and a balanced presentation `⟨x₁,…,xₙ ∣ r₁,…,rₙ⟩` of the trivial group that no finite sequence of AC moves turns into the trivial presentation.

## How it follows from the hypothesis
1. The hypothesis gives some `n` and relators `r` that present the trivial group but are not AC-reachable from the trivial presentation. We split into the cases `n = 0`, `n = 1` and `n ≥ 2`. The last case is exactly the Result, so we only have to rule out `n = 0` and `n = 1`.
2. `n = 0`: there is only one function on `Fin 0`, so `r` already is the trivial presentation and reflexivity reaches it. That contradicts the hypothesis.
3. `n = 1`, first step: every element of `F = FreeGroup (Fin 1)` is a power `aᵏ` of the generator `a`. This holds because `zpowers a = closure {a} = closure (range of) = ⊤`.
4. So `F` is commutative. Write the single relator as `w = aᵐ`. Then `zpowers w` is a normal subgroup, so the normal closure of `{w}` lies inside `zpowers w`.
5. The normal closure is all of `F`, so `a = (aᵐ)ʲ = a^(mj)` for some `j`.
6. Send this through the homomorphism `F → Multiplicative ℤ` that maps `a` to `1`. It gives `m·j = 1`, so `m = ±1`. Hence `w = a` or `w = a⁻¹`.
7. If `w = a`, the presentation is already trivial. If `w = a⁻¹`, one inversion move makes it trivial. Either way the presentation is AC-reachable, which contradicts the hypothesis. That leaves `n ≥ 2`.

## Why the hypothesis is needed
The Result says a specific AC counterexample exists. Nobody has certified one in any rank, and it is not known whether one exists. So the Result cannot be proved without assuming that a counterexample exists somewhere. The argument above adds the extra information that such a counterexample cannot sit in rank 0 or rank 1, because the conjecture holds in those ranks. The converse is immediate, so the Result is equivalent to the hypothesis but strictly sharper in what it says about the rank.

```lean
/-- The Andrews–Curtis conjecture fails in rank at least two. -/
def Result : Prop :=
  ∃ n : ℕ, 2 ≤ n ∧ ∃ r : Fin n → FreeGroup (Fin n),
    PresentsTrivial r ∧ ¬ Relation.ReflTransGen ACStep r (fun i => FreeGroup.of i)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: The English claim matches the Lean `Result` exactly. Both say there is an n ≥ 2 and an n-relator presentation of the trivial group on n generators that AC moves cannot reduce to the trivial presentation. There is no extra content in either direction.

FROM_WILD is NO because the Result is just the hypothesis restated. The Result implies the Hypothesis immediately, and the only step back is ruling out n = 0 and n = 1. That step is standard knowledge:
- n = 0 is the empty presentation.
- n = 1: the free group on one generator is ℤ, which is commutative. A single relator aᵐ has normal closure mℤ, so it presents the trivial group only when m = ±1, and then at most one inversion move makes it trivial.

None of this uses the wild part of the hypothesis. The submission's own text admits the two statements are equivalent. "Sharper about the rank" adds nothing, because the conjecture is normally stated only for rank ≥ 2. The rank-1 case being trivial is folklore, and every known candidate counterexample (such as the Akbulut–Kirby presentations AK(n), with AK(3) the shortest open one) already has rank ≥ 2. This is the hypothesis wrapped in a trivial case split.

My one search did not turn up a source that states the rank-1 case outright. Calling it KNOWN rests on the elementary argument above and on the literature stating the conjecture only for rank k ≥ 2, as in the Andrews–Curtis groups paper below.

Searches: "Andrews-Curtis conjecture rank one trivially true counterexample must have at least two generators".
- https://en.wikipedia.org/wiki/Andrews%E2%80%93Curtis_conjecture
- [Andrews-Curtis groups (arXiv 2506.23031)](https://arxiv.org/pdf/2506.23031): states the conjecture for rank k ≥ 2.
- [arXiv math/0302080](https://arxiv.org/abs/math/0302080): small two-generator cases (relator length ≤ 12) are AC-trivial.
- [What makes math problems hard for RL (arXiv 2408.15332)](https://arxiv.org/pdf/2408.15332): AK(3) is the shortest open candidate.

Verdict: not worth keeping.
