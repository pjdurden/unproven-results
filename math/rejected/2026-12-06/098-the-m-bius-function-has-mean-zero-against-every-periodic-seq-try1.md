# The Möbius function has mean zero against every periodic sequence

- Hypothesis: #98 Sarnak Mobius disjointness conjecture ([file](../../hypotheses/098-sarnak-mobius-disjointness-conjecture.md), [Lean](../../formal/H098.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [098-the-m-bius-function-has-mean-zero-against-every-periodic-seq-try1.lean](098-the-m-bius-function-has-mean-zero-against-every-periodic-seq-try1.lean)

## Result
Let `c : ℕ → ℝ` be periodic with period `q ≥ 1`, so `c(n+q) = c(n)` for all `n`. Then

  (1/N) ∑_{n<N} μ(n) c(n) → 0 as N → ∞.

Special cases:
- With `c ≡ 1` this gives `∑_{n<N} μ(n) = o(N)`, which is the elementary equivalent of the Prime Number Theorem.
- With `c` the indicator of the residue class `a mod q`, it says μ has mean zero on every arithmetic progression. This is the Möbius form of the Prime Number Theorem for arithmetic progressions.
- With `c` the real or imaginary part of a Dirichlet character, it gives `∑_{n<N} μ(n)χ(n) = o(N)`.

## How it follows from the hypothesis
1. (`wild_periodic_mod`) If `c` has period `q`, then `c(n mod q) = c(n)`. First prove `c(m + qk) = c(m)` by induction on `k`. Then write `n = n mod q + q⌊n/q⌋`.
2. (`wildRot`, `wild_rot_iter`) Let `T` be the rotation `i ↦ (i+1) mod q` on `Fin q`. By induction on `n`, `T^[n](0) = n mod q`.
3. (`wild_coverEntropy_finite`) Every self-map of a finite nonempty metric space has topological entropy zero:
   - A finite metric space is discrete, so `T` is continuous. It is also compact, so `T` is uniformly continuous.
   - For every entourage and every time `n`, the whole space is a dynamical cover. So the minimal cover has at most `|X|` points.
   - Hence `log(coverMincard n)/n ≤ log|X|/n`, and the right side tends to 0.
   - Taking the supremum over entourages gives entropy ≤ 0. Entropy is always nonnegative, so it equals 0.
4. (`WildCyc`, `main`) Take a copy `WildCyc q` of `Fin q` that carries only the metric induced from ℝ. This copy has no other topology attached, so there is no conflict with the topology Mathlib already puts on `Fin q`. The space is finite and T1, so it is compact and discrete. Therefore the rotation and `f(i) = c(i)` are continuous, and by step 3 the rotation has entropy zero. Apply the hypothesis with starting point `0`. By steps 2 and 1, `f(T^[n] 0) = c(n mod q) = c(n)`. So the averaged sums agree term by term, and the limit carries over.

## Why the hypothesis is needed
Taking `c ≡ 1`, the Result already contains `∑_{n<N} μ(n) = o(N)`, which is equivalent to the Prime Number Theorem. The general periodic case contains the Prime Number Theorem for arithmetic progressions. Mathlib proves neither of these, and it has no result giving cancellation in the partial sums of μ. All of the arithmetic content comes from the hypothesis, applied to the rotations of finite cyclic groups, which have zero entropy. The rest of the proof only checks that these systems satisfy the hypothesis's conditions.

```lean
open Filter Topology

/-- For every periodic real sequence `c` (period `q ≥ 1`), the Möbius function has
mean zero against `c`: `(1/N) ∑_{n<N} μ(n) c(n) → 0`. -/
def Result : Prop :=
  ∀ (c : ℕ → ℝ) (q : ℕ), 0 < q → (∀ n, c (n + q) = c n) →
    Tendsto
      (fun N : ℕ => (1 / (N : ℝ)) *
        ∑ n ∈ Finset.range N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * c n)
      atTop (𝓝 0)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: The English text matches the Lean `Result`: for periodic real `c` with period `q ≥ 1`, (1/N)∑_{n<N} μ(n)c(n) → 0. The special cases listed (c ≡ 1, indicators of residue classes, real and imaginary parts of Dirichlet characters) are all periodic, so the English adds nothing beyond `Result`.

It does not rest on the wild part, for two reasons:
- **It is known mathematics.** Mean zero of μ against every periodic sequence is the Möbius form of the Prime Number Theorem in arithmetic progressions, proved classically (Landau, via Dirichlet L-functions having no zeros on Re s = 1). It is a true theorem whether or not Sarnak's conjecture holds. The claim "the hypothesis is needed" only reflects what Mathlib lacks, not what is mathematically open.
- **It uses the hypothesis only as an instance.** The proof plugs in the rotation on the finite cycle ℤ/q. These are the most trivial zero-entropy systems, and the conjecture's own literature already treats them as the "PNT in APs" case. The dynamics plays no real role: steps 1–4 just check that a finite system qualifies. Davenport's theorem goes further than this result (it covers all rotations α, uniformly), and it is also unconditional.

Novelty: the literature states this explicitly. Disjointness of μ from periodic sequences is equivalent to PNT in APs (Wei, arXiv 1810.07360). The Sarnak survey (arXiv 1710.04039) presents PNT in APs as Möbius disjointness for the rotation on ℤ/k.

Verdict: not worth keeping. It is a special case of the hypothesis that is already a known theorem.

Sources:
- [Wei, arXiv 1810.07360](https://www.arxiv.org/pdf/1810.07360)
- [Ferenczi–Kułaga-Przymus–Lemańczyk, Sarnak's Conjecture: what's new (arXiv 1710.04039)](https://ar5iv.labs.arxiv.org/html/1710.04039)
- [Arbitrarily slow decay in the Möbius disjointness conjecture](https://ar5iv.labs.arxiv.org/html/2202.09491)
