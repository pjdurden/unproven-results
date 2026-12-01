# Lonely runner implies a uniform Dirichlet-type bound for common dilates

- Hypothesis: #63 Lonely runner conjecture ([file](../../hypotheses/063-lonely-runner-conjecture.md), [Lean](../../formal/H063.lean))
- Date: 2026-12-01
- Status: REJECTED
- Lean: [063-lonely-runner-implies-a-uniform-dirichlet-type-bound-for-com-try2.lean](063-lonely-runner-implies-a-uniform-dirichlet-type-bound-for-com-try2.lean)

## Result
Fix n nonzero reals d_1, ..., d_n and an integer m ≥ 2. Then there is a real dilation factor t with the following property. For every i, every denominator 1 ≤ b ≤ m and every integer a,

  |t·d_i − a/b| ≥ 1 / (b·(mn+1)).

So all n numbers t·d_1, ..., t·d_n are at the same time far from every fraction whose denominator is at most m.

This is the right scale for comparison. Dirichlet's theorem says every real x has a fraction a/b with b ≤ m and |x − a/b| ≤ 1/(b(m+1)). For n = 1 the constant 1/(b(m+1)) is optimal: take x = 1/(m+1). The Result says the same Dirichlet-optimal behaviour can be achieved for n numbers at once with a single common dilation. The only cost is that m+1 becomes mn+1.

## How it follows from the hypothesis
1. (`key`) Let S be a finite set of nonzero reals. Make |S|+1 runners: one at speed 0 and one at each speed s ∈ S. The speeds are distinct (`Fin.cons`, injectivity by `Fin.cases`). The hypothesis, applied to the runner at rest, gives a time t at which every other runner is at circle distance at least 1/(|S|+1) from it.
2. (`dist_runnerPos_zero`) The distance between the resting runner and runner s at time t is ‖t·s‖_{ℝ/ℤ} = |ts − round(ts)|.
3. Since `round_le` holds, |ts − a| ≥ |ts − round(ts)| for every integer a. So |ts − a| ≥ 1/(|S|+1) for all s ∈ S and all a ∈ ℤ.
4. Let S be the set of all products b·d_i with 1 ≤ b ≤ m, taken as the image of Fin n × Fin m. Every element is nonzero, and |S| ≤ mn because the image can only shrink the set. So 1/(|S|+1) ≥ 1/(mn+1).
5. For any b ≤ m and a ∈ ℤ: t·(b d_i) − a = (t d_i − a/b)·b. Dividing the bound from step 3 by b gives |t d_i − a/b| ≥ 1/(b(mn+1)).

## Why the hypothesis is needed
The numbers b·d_i are mn speeds, and they can be in general position. The Result asks for a dilation that keeps all of them at least 1/(mn+1) from the integers. That is the full-strength lonely runner bound for this family of speeds.

The elementary approach is a union bound over the bad sets near the Farey fractions of order m. Those sets have total measure about (12/π²)·mn·c for an interval radius c/b. So that argument only works for constants c below roughly 0.82/(mn), which is a fixed factor short of 1/(mn+1). The general unconditional bounds for the lonely runner problem are of order 1/(2N) for N speeds, with lower-order improvements. They fall short too.

The restriction m ≥ 2 is what makes the Result a consequence of the conjecture and not a restatement of it. For m = 1 the statement would be the conjecture itself. For m ≥ 2, the bound on distance from the integers drops to 1/(mn+1), but the Result adds simultaneous control at every denominator up to m. The case n = 1 is exactly the optimality of Dirichlet's theorem.

```lean
/-- For any `n` nonzero reals `d i` and any `m ≥ 2` there is a common dilation `t` such that
each `t * d i` stays at distance at least `1 / (b * (m * n + 1))` from every fraction `a / b`
with denominator `1 ≤ b ≤ m` (Dirichlet's bound `1 / (b * (m + 1))`, which is sharp for one
number, degraded only to `m * n + 1` for `n` numbers at once). -/
def Result : Prop :=
  ∀ (n m : ℕ), 2 ≤ m → ∀ d : Fin n → ℝ, (∀ i, d i ≠ 0) →
    ∃ t : ℝ, ∀ i : Fin n, ∀ b : ℕ, 1 ≤ b → b ≤ m → ∀ a : ℤ,
      1 / ((b : ℝ) * (((m * n : ℕ) : ℝ) + 1)) ≤ |t * d i - (a : ℝ) / (b : ℝ)|
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH.** The English statement ("for n nonzero reals d_i and m ≥ 2 there is a t with |t·d_i − a/b| ≥ 1/(b(mn+1)) for all i, all 1 ≤ b ≤ m and all a ∈ ℤ") is the same as the Lean `Result`. One side remark is wrong: the mn speeds b·d_i "can be in general position" is false, because by construction they are rationally dependent (b·d_i is a multiple of d_i). That remark is not part of the claim itself, so MATCH holds.
- **FROM_WILD.** The Result is the conjecture applied to one family of speeds, a plain special case:
  - Multiply through by b and the Result says ‖t·(b·d_i)‖ ≥ 1/(mn+1) for every speed in S = {b·d_i : b ≤ m, i ≤ n}. That is exactly the lonely runner statement for the |S| ≤ mn speeds in S, with the runner at speed 0 as the lonely one.
  - The proof in steps 1–5 just plugs this S into the conjecture, then rescales and handles rounding. Nothing else is added.
  - The submission's own note admits that with m = 1 the Result *is* the conjecture. Taking m ≥ 2 only restricts the speed sets to families closed under multiplying by 1..m. That makes the Result weaker than the hypothesis, not a separate consequence of it.
  - Renaming ‖b·t·d‖ as "distance to a/b" and comparing it with Dirichlet's theorem is just a relabelling.
  - The n = 1 case is trivial: take t·d = 1/(m+1).
  - So the hypothesis is used only by instantiating it at a chosen family of speeds. It is a special case, so the answer is NO.
  - Unresolved: speed sets closed under multiplying by 1..m might be provable without the conjecture. I did not try to settle this, and I did not rely on the authors' union-bound heuristic. The answer does not depend on it either way.
- **NOVELTY.** One search ("lonely runner conjecture consequence simultaneous Diophantine approximation dilation far from fractions denominator at most m") found only general background. This includes the Diophantine-approximation origin of the conjecture (Wills) and a section on simultaneous-approximation variants in arXiv 2301.12182. It did not turn up this exact "common dilation far from Farey fractions of order m" statement. Since the statement is a direct rewording of the conjecture on one speed family, its absence from the search tells us little.

Sources:
- [Lonely runner conjecture – Wikipedia](https://en.wikipedia.org/wiki/Lonely_runner_conjecture)
- [Deep lattice points in zonotopes, lonely runners, and lonely rabbits (arXiv 2301.12182)](https://arxiv.org/pdf/2301.12182)
- [Survey arXiv 2409.20160](https://www.arxiv.org/pdf/2409.20160)
- [Barely lonely runners and very lonely runners (arXiv 1912.06034)](https://arxiv.org/pdf/1912.06034)
