# In a one-state closed universe, every overlap is unchanged when its two states are swapped, and its square (no complex conjugate) equals the product of the norms

- Hypothesis: #22 A closed universe has only one quantum state ([file](../../hypotheses/022-a-closed-universe-has-only-one-quantum-state.md), [Lean](../../formal/H022.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [022-in-a-one-state-closed-universe-every-overlap-is-unchanged-wh-try3.lean](022-in-a-one-state-closed-universe-every-overlap-is-unchanged-wh-try3.lean)

## Result
Take any two closed-universe preparations a and b. Their nonperturbative overlap does not change when the two states are swapped:

G(a,b) = G(b,a).

Its square, taken without complex conjugation, equals the product of the norms:

G(a,b)² = G(a,a)·G(b,b).

A general inner product is only Hermitian, so G(b,a) is normally the complex conjugate of G(a,b). Here, reversing the order leaves the overlap unchanged. Equivalently, every overlap is a real number, so complex-conjugating all overlaps leaves the theory unchanged. When both states have nonzero norm, their normalized overlap is exactly +1 or −1. Two states can then differ only by a sign, and superposing them gives either full constructive or full destructive interference.

## How it follows from the hypothesis
1. Fix a and b and take the family (a,b). The path integral gives a PSD inner product, so the 2×2 Gram matrix is Hermitian. This gives conj G(b,a) = G(a,b) and conj G(a,a) = G(a,a). So Re G(b,a) = Re G(a,b), Im G(b,a) = −Im G(a,b), and Im G(a,a) = 0.
2. A 2×2 matrix of rank at most 1 has determinant zero, because a nonzero determinant would make it invertible and give it rank 2. Clause (ii) therefore gives G(a,a)G(b,b) − G(a,b)G(b,a) = 0 over ℂ.
3. Clause (iii), the reality clause, gives the same identity for the realified Gram matrix: Re G(a,a)·Re G(b,b) − Re G(a,b)·Re G(b,a) = 0 over ℝ.
4. Take the real part of the complex identity from step 2 and subtract the real identity from step 3. Using step 1, what remains is (Im G(a,b))² = 0, so Im G(a,b) = 0.
5. Combined with step 1, this gives G(b,a) = G(a,b), which is the first part of the Result.
6. Putting this back into the complex determinant identity from step 2 gives G(a,b)² = G(a,a)G(b,b), which is the second part.

## Why the hypothesis is needed
Take the world whose feature vector is 1 for state 0 and i for every other state. Its inner product G(a,b) = v_a·conj(v_b) is PSD, all its complex Gram matrices have rank 1, and some state has nonzero norm. So it satisfies every part of the hypothesis except reality, clause (iii). In this world G(0,1) = −i and G(1,0) = i, so the Result fails. Higher-rank real kernels, such as the Kronecker one, satisfy the first part of the Result but not the second. The Result therefore needs the wild "and real" part, which a general complex one-state space does not provide.

```lean
/-- Reciprocity of closed-universe overlaps: every nonperturbative overlap is unchanged
  when the two states are swapped, and its square, taken without complex conjugation,
  equals the product of the norms (normalized overlaps are exactly ±1). -/
def Result (w : World) : Prop :=
  ∀ a b : ℕ, w.G a b = w.G b a ∧ w.G a b ^ 2 = w.G a a * w.G b b
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English states the two Lean conjuncts: G(a,b) = G(b,a), and G(a,b)² = G(a,a)·G(b,b). The extra lines ("every overlap is real", "normalized overlap is ±1", "states differ only by a sign") follow at once from these plus the PSD modelling assumption, which gives G(a,a) ≥ 0. They don't claim more than the Result, so this is acceptable. "Superposing gives full constructive or destructive interference" is interpretation only.
- **From the wild part: no.** The Result is just the hypothesis itself, clauses (ii) and (iii), applied to pairs of states. "One-dimensional and real" means every prepared state equals c_a·Ω with c_a real. So G(a,b) = c_a·c_b·‖Ω‖², which is symmetric and makes Cauchy–Schwarz an equality. Everything else is linear algebra on a 2×2 matrix: a rank ≤ 1 matrix has zero determinant, and comparing the complex and real determinants gives (Im G)² = 0. The countermodel only shows that the reality clause is used, and it is used as a definition, not as a physical input. So the Result is a restatement of "one real state" in terms of the Gram matrix, with no new physical content.
- **Novelty: known.** Harlow–Usatyuk–Zhao, arXiv:2501.02359 (https://arxiv.org/abs/2501.02359), says in its abstract that the closed-universe Hilbert space is "one-dimensional and real". Overlaps of real multiples of one vector being real, symmetric and saturating Cauchy–Schwarz is textbook linear algebra. I didn't search further because the statement is immediate from the definition.
- **Verdict: don't keep it.** It's a restatement or special case of the hypothesis, not a new consequence.
