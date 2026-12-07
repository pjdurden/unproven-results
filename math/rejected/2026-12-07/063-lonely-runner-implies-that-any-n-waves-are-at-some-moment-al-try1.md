# Lonely runner implies that any n waves are at some moment all at or below cos(2π/(n+1))

- Hypothesis: #63 Lonely runner conjecture ([file](../../hypotheses/063-lonely-runner-conjecture.md), [Lean](../../formal/H063.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [063-lonely-runner-implies-that-any-n-waves-are-at-some-moment-al-try1.lean](063-lonely-runner-implies-that-any-n-waves-are-at-some-moment-al-try1.lean)

## Result

Take any natural number n and any real frequencies a₁, …, aₙ, all nonzero. Repeated values and negative values are allowed. Then at some time t ≥ 0, every wave cos(2π aᵢ t) is at most cos(2π/(n+1)).

Two cases: for n = 1, some wave cos(2π a t) reaches −1. For n = 2, two nonzero waves are at some moment both at or below −1/2.

## How it follows from the hypothesis

1. Remove repeated frequencies. Let s be the set of values of a, and let m be its size, so m ≤ n. No element of s is 0. List the elements of s in increasing order as e₀ < … < e_{m−1}. This listing is injective, and its image is exactly s.
2. Add a runner with speed 0. Define m+1 speeds by v₀ = 0 and v_{j+1} = e_j. The e_j are distinct and none of them is 0, so these speeds are pairwise distinct.
3. Apply the hypothesis to runner 0, which never moves. This gives a time t ≥ 0 at which runner 0 is at circle distance at least 1/(m+1) from every runner j+1.
4. Fix any index i. Since aᵢ is in s, aᵢ = e_j for some j. Runner 0 sits at the origin, so its distance to runner j+1 is the circle norm ‖t aᵢ‖. Since m ≤ n, this gives ‖t aᵢ‖ ≥ 1/(m+1) ≥ 1/(n+1).
5. Turn the distance bound into a cosine bound. Write x = t aᵢ and r = x − round(x), so |r| ≤ 1/2. Cosine has period 2π and is even, so cos(2πx) = cos(2π|r|). Also 2π/(n+1) ≤ 2π|r| ≤ π, and cosine is decreasing on [0, π]. So cos(2πx) ≤ cos(2π/(n+1)).

## Why the hypothesis is needed

Take n distinct positive integer frequencies. For these, cos(2πx) ≤ cos(2π/(n+1)) holds exactly when ‖x‖ ≥ 1/(n+1). So the Result gives a t with ‖t aᵢ‖ ≥ 1/(n+1) for every i. That is the lonely runner conjecture for n+1 runners, in the form where one runner stands still, and it is open for large n. The Result covers every n, so no finite set of proved cases can establish it. Steps 1 to 5 handle the extra generality: repeated frequencies, negative frequencies, and the cosine form. The open core comes only from the hypothesis.

```lean
/-- For any `n` nonzero real frequencies (repetitions and signs allowed), some time `t ≥ 0`
puts every wave `cos (2π aᵢ t)` at or below `cos (2π / (n+1))`. -/
def Result : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ), (∀ i, a i ≠ 0) →
    ∃ t : ℝ, 0 ≤ t ∧ ∀ i : Fin n,
      Real.cos (2 * Real.pi * (a i * t)) ≤ Real.cos (2 * Real.pi / ((n : ℝ) + 1))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: The English text matches the Lean statement. Both say: for any n nonzero real frequencies, with repeats and signs allowed, there is a t ≥ 0 at which every cos(2π aᵢ t) is at most cos(2π/(n+1)). The special cases also check out: for n=1, cos π = −1, and for n=2, cos(2π/3) = −1/2.

FROM_WILD is NO because the Result is just the lonely runner conjecture restated, so the hypothesis is not doing any new work.
- **Same statement in other words.** For x real, cos(2πx) ≤ cos(2π/(n+1)) holds exactly when ‖x‖ ≥ 1/(n+1). That is periodicity, evenness and monotonicity of cosine. So the Result says: for nonzero speeds a₁…aₙ there is a t with ‖t aᵢ‖ ≥ 1/(n+1) for all i. That is the textbook "one runner stands still" form of the conjecture for n+1 runners (Wills 1967, Cusick's view-obstruction version).
- **The extra generality is cosmetic.** Allowing negative speeds changes nothing, because ‖−x‖ = ‖x‖. Repeated speeds only lower the runner count, and the bound gets easier when there are fewer runners.
- **The two are equivalent.** Going back from the Result to the Hypothesis is the standard step of subtracting runner i's speed from everyone. So the Result is not a consequence that sits apart from the conjecture.
- **The proof's own admission.** The "Why the hypothesis is needed" section says the Result for distinct integer speeds *is* the lonely runner conjecture. The 5-step derivation is just relabelling plus a cosine identity.

This is the case the rubric excludes: "a restatement or special case." Lean checking it adds nothing beyond a change of notation.

NOVELTY: The distance form ‖t vᵢ‖ ≥ 1/(n+1) is the standard formulation, as used by Wikipedia, Tao, Zhu and Barajas–Serra. My search found no paper that writes out the cosine version, but turning one into the other is a one-line identity, so it is not new mathematics. Search used: "lonely runner conjecture equivalent cosine formulation cos(2π t v_i) ≤ cos(2π/(n+1))".

A side point: the hypothesis blurb's "only up to 13 runners" may be out of date or wrong. I didn't verify it, and it doesn't change the verdict.

Verdict: don't keep it. It is the conjecture itself in cosine notation.

Sources:
- [Lonely runner conjecture – Wikipedia](https://en.wikipedia.org/wiki/Lonely_runner_conjecture)
- [Tao, Some remarks on the lonely runner conjecture (arXiv:1701.02048)](https://arxiv.org/pdf/1701.02048v2)
- [Barely lonely runners and very lonely runners (arXiv:1912.06034)](https://arxiv.org/pdf/1912.06034)
- [The lonely runner with seven runners (arXiv:0710.4495)](https://arxiv.org/pdf/0710.4495)
- [arXiv:1606.01783](https://arxiv.org/abs/1606.01783v2)
- [Cosine Sign Correlation (arXiv:2212.02496)](https://arxiv.org/pdf/2212.02496)
