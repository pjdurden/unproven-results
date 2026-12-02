# The Möbius function is orthogonal to every periodic sequence

- Hypothesis: #98 Sarnak Mobius disjointness conjecture ([file](../../hypotheses/098-sarnak-mobius-disjointness-conjecture.md), [Lean](../../formal/H098.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [098-the-m-bius-function-is-orthogonal-to-every-periodic-sequence-try1.lean](098-the-m-bius-function-is-orthogonal-to-every-periodic-sequence-try1.lean)

## Result

Take any period `q ≥ 1` and any real sequence `a` with `a (n + q) = a n` for all `n`. Then

`(1/N) ∑_{n<N} μ(n) a(n) → 0`.

Real Dirichlet characters and indicators of residue classes are periodic sequences, so this covers them. In particular, `μ` has mean zero along every arithmetic progression `n ≡ r (mod q)`. In classical analytic number theory, these statements together are about as strong as the prime number theorem in arithmetic progressions.

## How it follows from the hypothesis

1. A map on a single point `{x}` has cover entropy at most `0`. The set `{x}` is a dynamical `(U, n)`-cover of itself, because every entourage contains the diagonal. So `coverMincard T {x} U n ≤ 1` and `log(coverMincard)/n ≤ 0` for every `n`. Taking the limsup and then the supremum over entourages gives `coverEntropy T {x} ≤ 0`.
2. The entropy of a union is the maximum of the two entropies, and the empty set has entropy `⊥`. Induction over finsets then gives `coverEntropy T s ≤ 0` for every finite set `s`. If `X` is finite, `univ` is such a set.
3. For the lower bound, the trivial entourage `univ` has entropy `0`, so `0 ≤ coverEntropyInf T univ ≤ coverEntropy T univ`. Combined with step 2, every self-map of a nonempty finite metric space has `coverEntropy = 0`.
4. Write `q = k+1`. Let `X = {m : ℕ // m < k+1}`. It is a metric subspace of `ℕ`, so it is discrete, finite and compact. Let `T m = (m + 1) mod (k+1)` be the rotation. `T` is continuous because the topology is discrete, and step 3 says it has zero entropy.
5. By induction on `n`, the value of `T^[n] 0` is `n mod (k+1)`, using `(n mod q + 1) mod q = (n+1) mod q`. Take the observable `f m = a m`, which is continuous because the topology is discrete. Then periodicity gives `f (T^[n] 0) = a (n mod q) = a n`.
6. Applying the hypothesis to `(X, T, f, 0)` gives exactly the averaged sum in the Result.

## Why the hypothesis is needed

The case `a ≡ 1` of the Result says that `μ` has mean zero, which is equivalent to the prime number theorem. The Result also gives mean zero for `μ` twisted by every real-valued periodic sequence. That includes real Dirichlet characters and indicators of residue classes, which is about as strong as the prime number theorem in arithmetic progressions. Mathlib proves none of these statements. Proving them directly would need either nonvanishing and Tauberian arguments for Dirichlet `L`-functions on `Re s = 1`, or an elementary argument of Selberg type. The hypothesis supplies all of this at once, because periodic sequences are exactly the orbit sequences of rotations on finite cycles, and those systems have zero entropy.

```lean
open Filter Topology Finset

/-- The Möbius function is asymptotically orthogonal to every periodic real sequence. -/
def Result : Prop :=
  ∀ (q : ℕ) (a : ℕ → ℝ), 0 < q → Function.Periodic a q →
    Tendsto
      (fun N : ℕ => (1 / (N : ℝ)) *
        ∑ n ∈ range N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * a n)
      atTop (𝓝 0)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches the Lean Result: for real `a` with period `q ≥ 1`, (1/N)·Σ_{n<N} μ(n)a(n) → 0. Two small points. The English says "about as strong as" the prime number theorem in arithmetic progressions, but the Result is actually equivalent to it. And the Result only covers real-valued sequences, but complex Dirichlet characters follow by linearity, so nothing is overclaimed.
- **From wild: no.** The Result is the finite-system case of Sarnak's conjecture: periodic sequences are orbits of rotations on a finite cycle. That case is classical. It is equivalent to the prime number theorem in arithmetic progressions, which has been proved since de la Vallée Poussin and Landau. The open, "wild" part of the hypothesis (every zero-entropy system with infinite state space) is never used. The derivation just picks a finite discrete system, and the only real work is showing that a finite system has zero entropy. Mathlib doesn't have PNT in arithmetic progressions, which explains why the hypothesis was convenient. But it is not doing any mathematical work: the Result is known mathematics, reached through a trivial special case of the hypothesis.
- **Novelty: known.** The literature states this as the standard "trivial case" of Sarnak's conjecture:
  - Ferenczi–Kułaga-Przymus–Lemańczyk (the hypothesis's own source) recast PNT in arithmetic progressions as Möbius disjointness of the rotation mod k.
  - Konieczny says that for finite systems the conjecture reduces to PNT in arithmetic progressions.
  - Fei Wei says Möbius disjointness from periodic functions is equivalent to PNT in arithmetic progressions.
- Search used: "Sarnak conjecture periodic sequences Möbius orthogonality equivalent prime number theorem in arithmetic progressions".
- **Verdict:** not worth keeping. It is a special case of a long-proved classical theorem, dressed up as a consequence of an open conjecture.

Sources:
- [Sarnak's Conjecture – what's new (arXiv:1710.04039)](https://arxiv.org/pdf/1710.04039)
- [ar5iv version](https://ar5iv.labs.arxiv.org/html/1710.04039)
- [Konieczny, Möbius orthogonality for q-semimultiplicative sequences (arXiv:1808.06196)](https://arxiv.org/pdf/1808.06196)
- [Fei Wei (arXiv:1810.07360)](https://www.arxiv.org/pdf/1810.07360)
- [arXiv:2509.17474](https://arxiv.org/pdf/2509.17474)
