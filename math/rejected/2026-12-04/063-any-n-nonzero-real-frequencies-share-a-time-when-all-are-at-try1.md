# Any n nonzero real frequencies share a time when all are at least 1/(n+1) from an integer

- Hypothesis: #63 Lonely runner conjecture ([file](../../hypotheses/063-lonely-runner-conjecture.md), [Lean](../../formal/H063.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [063-any-n-nonzero-real-frequencies-share-a-time-when-all-are-at-try1.lean](063-any-n-nonzero-real-frequencies-share-a-time-when-all-are-at-try1.lean)

## Result

Take any n and any list a_1, ..., a_n of nonzero real numbers. Repeats and signs are allowed. Then there is a real time t such that each t·a_i is at distance at least 1/(n+1) from the nearest integer:

  1/(n+1) ≤ |t·a_i − round(t·a_i)| for all i.

Put another way, the open sets {t : ‖t·a_i‖ < 1/(n+1)} never cover the real line.

## How it follows from the hypothesis

1. On the unit circle, the norm of the image of a real number x is |x − round x|. This is `norm_coe_unit`, which follows from `AddCircle.norm_eq` with p = 1.
2. Changing the sign of x does not change that norm (`norm_coe_neg`). So |t·|a| − round(t·|a|)| = |t·a − round(t·a)| (`frac_abs`), and only the absolute values |a_i| matter.
3. Remove repeats. Let S be the finite set {|a_i|}. Its size m satisfies m ≤ n. Also 0 is not in S, because every a_i is nonzero.
4. Build m+1 runners. Runner 0 has speed 0. The others run at the distinct speeds in S, listed through `S.equivFin`. These speeds are pairwise distinct by `Fin.cons_injective_iff`, using 0 ∉ S and the fact that the enumeration is injective.
5. Apply the hypothesis to runner 0. This gives a time t at which every other runner is at arc distance at least 1/(m+1) from the stationary runner at the origin.
6. The distance from the origin to the runner with speed s is ‖t·s‖ = |t·s − round(t·s)| (`dist_runner_zero`). For each i, the runner with speed |a_i| is in the group, so step 2 gives 1/(m+1) ≤ |t·a_i − round(t·a_i)|.
7. Since m ≤ n, we have 1/(n+1) ≤ 1/(m+1), which finishes the proof.

## Why the hypothesis is needed

The Result is the lonely runner conjecture seen from a stationary runner. It extends that form to arbitrary nonzero real frequencies, with repeats and signs allowed. Proving it directly for all n would settle every configuration of n+1 runners in which one runner stands still. By shifting to that runner's frame, this case covers the general conjecture, which is open beyond small numbers of runners. The thresholds proved unconditionally for general n are much weaker than 1/(n+1). Without the hypothesis, nothing provides a time t that beats all n frequencies at the sharp threshold.

```lean
/-- For any `n` nonzero real frequencies there is a time at which every multiple `t * a i`
is at distance at least `1 / (n + 1)` from the nearest integer. -/
def Result : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ), (∀ i, a i ≠ 0) →
    ∃ t : ℝ, ∀ i, (1 : ℝ) / ((n : ℝ) + 1) ≤ |t * a i - round (t * a i)|
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim says the same thing as the Lean `Result`. It covers any n nonzero reals, with repeats and signs allowed, and asks for one t such that ‖t·a_i‖ ≥ 1/(n+1) for every i. It claims nothing more.
- **From the wild part.** This is a restatement, not a consequence. The Result is the usual "one runner stands still" form of the lonely runner conjecture, using the convention that n counts the moving runners. The proof only does routine work: it takes absolute values, removes repeated speeds, adds a speed-0 runner, applies the hypothesis to that runner, and then uses 1/(n+1) ≤ 1/(m+1). The "Why the hypothesis is needed" section admits this. It says proving the Result directly would settle the general conjecture. So the Result is about as hard as the hypothesis and adds no new mathematics. Letting the frequencies be real, signed or repeated is not new either, since the reduction to distinct positive integer speeds is standard.
- **Novelty.** I fetched the Wikipedia article (https://en.wikipedia.org/wiki/Lonely_runner_conjecture). It states the version where the runner to be lonely is stationary and the others have nonzero speeds, written with fractional parts and a 1/n bound. A footnote gives the 1/(n+1) version for authors who count n as the number of moving runners. The article also notes that the conjecture reduces to integer speeds and that the integer case implies the real case. The Result is therefore a known equivalent form, the textbook view-obstruction formulation (Wills 1967; Cusick 1973).
- **Verdict.** Don't keep it. The Result is just a textbook restatement of the hypothesis.

Sources:
- [Lonely runner conjecture – Wikipedia](https://en.wikipedia.org/wiki/Lonely_runner_conjecture)
