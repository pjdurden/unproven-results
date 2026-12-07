# Every finite family of nonzero real frequencies can be kept 1/(n+1) away from the integers at one time

- Hypothesis: #63 Lonely runner conjecture ([file](../../hypotheses/063-lonely-runner-conjecture.md), [Lean](../../formal/H063.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [063-every-finite-family-of-nonzero-real-frequencies-can-be-kept-try1.lean](063-every-finite-family-of-nonzero-real-frequencies-can-be-kept-try1.lean)

## Result
Take any n nonzero real numbers d_1, ..., d_n. Repeats are allowed, and they may have either sign. Then there is a single real time t at which every product t·d_i is at distance at least 1/(n+1) from the nearest integer:

  ‖t·d_i‖ ≥ 1/(n+1) for all i.

This is a simultaneous Diophantine statement about real numbers with no conditions attached. It does not mention runners or circles.

## How it follows from the hypothesis
1. Write ‖x‖ for |x - round x|. This equals the norm of x in ℝ/ℤ (`distToInt_eq_norm`, via `AddCircle.norm_eq`). The norm on ℝ/ℤ is symmetric, so ‖-x‖ = ‖x‖ (`distToInt_neg`). From this, ‖t·d‖ = ‖t·|d|‖ (`distToInt_mul_abs`). So the signs of the d_i can be dropped.
2. Collect the absolute values into a finite set S = {|d_1|, ..., |d_n|}. This merges any repeats, so its size m satisfies m ≤ n. Every element of S is strictly positive because each d_i ≠ 0.
3. List S as an injective sequence e_0 < ... < e_{m-1}. Then form m+1 runner speeds: 0, followed by e_0, ..., e_{m-1}. These speeds are pairwise distinct, because the e_j are distinct and none of them is 0 (`Fin.cons_injective_iff`).
4. Apply the hypothesis with k = m+1 runners to the runner with speed 0. This gives a time t ≥ 0 at which that runner is at circle distance at least 1/(m+1) from every runner with speed e_j.
5. The distance on the circle between runner 0 and runner e_j at time t is ‖t·e_j‖ (`dist_runnerPos_zero`).
6. Each |d_i| is one of the e_j. By step 1, ‖t·d_i‖ = ‖t·|d_i|‖ ≥ 1/(m+1). Since m ≤ n, 1/(m+1) ≥ 1/(n+1), which gives the claim.

## Why the hypothesis is needed
The Result is at least as strong as the conjecture itself. Start from runners with distinct speeds v_1, ..., v_k and pick a runner i. Apply the Result to the k-1 nonzero differences v_j - v_i. This gives a time t, which can be replaced by |t| because ‖-x‖ = ‖x‖, at which runner i is at distance at least 1/k from all the others. So proving the Result outright would settle the lonely runner conjecture for every number of runners, and that problem is open. Only small cases are elementary; for example, n = 1 just needs t = 1/(2|d_1|). The uniform bound for all n comes from the hypothesis.

```lean
/-- Distance from a real number to the nearest integer. -/
def distToInt (x : ℝ) : ℝ := |x - round x|

/-- For any finite family of nonzero real numbers `d i` (repeats and signs allowed), some
single real `t` puts every `t * d i` at distance at least `1 / (n + 1)` from the integers,
where `n` is the size of the family. -/
def Result : Prop :=
  ∀ (ι : Type) [Fintype ι] (d : ι → ℝ), (∀ i, d i ≠ 0) →
    ∃ t : ℝ, ∀ i, 1 / ((Fintype.card ι : ℝ) + 1) ≤ distToInt (t * d i)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim matches the Lean `Result`. Both say: for any n nonzero real numbers, with repeats and either sign allowed, there is one real t such that each ‖t·d_i‖ ≥ 1/(n+1). Here n = `Fintype.card ι`, and `distToInt` is |x − round x|, the distance to the nearest integer. The English adds nothing that the Lean statement lacks.
- **From the wild part: NO, because the Result restates the hypothesis.** It is the textbook "shifted" form of the lonely runner conjecture. You make one runner stationary and look at the other runners' speed differences, so n speeds stand for n+1 runners. The writeup's own "Why the hypothesis is needed" section shows the two statements imply each other. The derivation only uses well-known reductions: a negative speed is the same as running the other way, and repeated speeds can be merged, which only makes the bound better. So the Result depends on the open conjecture in full, but only because it is the conjecture said another way. That makes it worthless as a new consequence.
- **Novelty: KNOWN.** This form is the standard statement in the literature. Barajas and Serra (arXiv 2409.20160) give it as min_i ‖t v_i‖ ≥ 1/(n+1), and they note the stationary runner is dropped and that the speeds need not be distinct. Bohman, Holzman and Kleitman showed that integer speeds are enough. Wikipedia gives the same reformulation.
- **Searches.** One web search: "lonely runner conjecture equivalent formulation n nonzero real speeds distance 1/(n+1) from nearest integer".
- **Verdict:** reject. This is a known equivalent of the conjecture, not a consequence of it.

Sources:
- [arXiv 2409.20160](https://www.arxiv.org/pdf/2409.20160)
- [The Lonely Runner Conjecture, arXiv 1211.2482](https://arxiv.org/pdf/1211.2482)
- [Some remarks on the lonely runner conjecture, arXiv 1701.02048](https://arxiv.org/pdf/1701.02048)
- [A few more Lonely Runners, arXiv 2211.08749](https://arxiv.org/pdf/2211.08749)
- [Wikipedia: Lonely runner conjecture](https://www.wikipedia.org/wiki/Lonely_runner_conjecture)
- [Covering radius of lattice zonotopes / view-obstructions, arXiv 1609.01939](https://arxiv.org/pdf/1609.01939)
