# The Möbius function averages to zero against every periodic sequence

- Hypothesis: #98 Sarnak Mobius disjointness conjecture ([file](../../hypotheses/098-sarnak-mobius-disjointness-conjecture.md), [Lean](../../formal/H098.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [098-the-m-bius-function-averages-to-zero-against-every-periodic-try1.lean](098-the-m-bius-function-averages-to-zero-against-every-periodic-try1.lean)

## Result
For every period q ≥ 1 and every q-periodic sequence a : ℕ → ℝ,

(1/N) ∑_{n<N} μ(n) a(n) → 0 as N → ∞.

Some special cases follow:
- Taking a ≡ 1 gives M(N) = o(N), which is equivalent to the Prime Number Theorem.
- Taking a to be the indicator of n ≡ r (mod q) shows that μ has mean zero on every arithmetic progression.
- Taking a to be the real or imaginary part of a Dirichlet character gives ∑_{n<N} μ(n)χ(n) = o(N).

## How it follows from the hypothesis
1. Write q = m + 1. Let X = `Cyc m`, which is a copy of Fin (m+1). Give X the metric it inherits from ℕ through the injective map i ↦ i.val. Let T(i) = i + 1, with the addition taken modulo m+1. X is finite, so it is compact. A finite metric space is T1 and therefore discrete, so T and every function f : X → ℝ are continuous.
2. (`entropy_zero`) Any finite nonempty metric space with any self-map has zero topological entropy:
   - Every entourage U contains the diagonal, and so does each of its dynamical refinements.
   - So the whole space is a dynamical (U, n)-cover of itself, and the minimal cover size is at most |X|.
   - This gives log(mincard_n)/n ≤ log|X|/n. The right side tends to 0 in EReal, so each limsup is at most 0 and so is their supremum.
   - Entropy is always nonnegative, so it equals 0.
3. (`rot_iter`) By induction, using val(x + 1) = (val x + 1 mod q) mod q, the value of Tⁿ(0) is n mod (m+1).
4. (`periodic_mod`) For a q-periodic sequence, induction on k gives a(r + qk) = a(r). Since n = n mod q + q·(n / q), this gives a(n mod q) = a(n).
5. Apply the hypothesis to (X, T), the observable f(i) = a(val i), and the starting point 0. Steps 3 and 4 give f(Tⁿ 0) = a(n). So the average in the hypothesis is exactly the average in the Result.

## Why the hypothesis is needed
The Result includes the statement ∑_{n<N} μ(n) = o(N), which is equivalent to the Prime Number Theorem. It also includes the Möbius form of the Prime Number Theorem in arithmetic progressions. Mathlib has no such Möbius cancellation estimate. In this derivation the cancellation comes only from Sarnak's disjointness statement, applied to finite rotations. Their zero entropy is proved directly from the definitions.

```lean
open Filter Topology Finset

/-- The Möbius function has mean zero against every periodic real sequence. -/
def Result : Prop :=
  ∀ (q : ℕ), 0 < q → ∀ a : ℕ → ℝ, Function.Periodic a q →
    Tendsto (fun N : ℕ => (1 / (N : ℝ)) *
      ∑ n ∈ range N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * a n) atTop (𝓝 0)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English claim states what Result says: for every q ≥ 1 and every q-periodic real sequence a, (1/N) Σ_{n<N} μ(n)a(n) → 0. It doesn't claim more than that. The listed special cases (a ≡ 1, indicators of residue classes, real and imaginary parts of characters) are just instances of Result.
- **FROM_WILD ,  NO.** Result is a classical theorem. It is equivalent to the Prime Number Theorem in arithmetic progressions in its Möbius form: Σ_{n≤x} μ(n)χ(n) = o(x) for every Dirichlet character χ, and every periodic sequence is a combination of characters on the coprime residues plus a sieving over divisors of q. This goes back to Landau and de la Vallée Poussin and is textbook material. The hypothesis is applied to only one class of system, the finite cyclic rotations (orbits of x ↦ x+1 mod q). The field treats that case as the trivial base case of Sarnak's conjecture. Its "proof" from the conjecture is just choosing one system, and the zero-entropy lemma for finite spaces is routine. None of the hard part of the conjecture is used: positive-dimensional systems, nilsystems, horocycle flows, general zero-entropy systems. So Result is a known theorem that happens to be a special case of the hypothesis. The argument in "Why the hypothesis is needed" only shows that Mathlib lacks PNT in arithmetic progressions. It does not show that the result depends on Sarnak's conjecture. That is a formalisation gap, not a mathematical dependence.
- **NOVELTY ,  KNOWN.** The literature states explicitly that Möbius disjointness for periodic sequences (finite rotations) is equivalent to PNT in arithmetic progressions, and that it is the standard known case of Sarnak's conjecture.
  - Fei Wei, arXiv 1704.03506 / El Abdalaoui–Kułaga-Przymus–Lemańczyk–de la Rue: disjointness holds for finite rotations, and disjointness from periodic functions is equivalent to PNT in arithmetic progressions.
  - Ferenczi–Kułaga-Przymus–Lemańczyk, "Sarnak's Conjecture from the Ergodic Theory Point of View", arXiv 2009.04757: "all periodic sequences are orthogonal to μ."
  - Springer, Monatsh. Math. (doi 10.1007/s00605-015-0808-6): lists rotations among the known cases.
- **Verdict:** Not worth keeping as evidence about the hypothesis. It only re-derives a century-old theorem by plugging the most trivial system into a much stronger conjecture. Its only use would be as a Lean bridge lemma, and even then it would be better to prove it from PNT in arithmetic progressions if that gets into Mathlib.

Sources:
- [arXiv 1704.03506 (finite rotations / Möbius disjointness)](https://arxiv.org/pdf/1704.03506v1)
- [arXiv 2009.04757 ,  Sarnak's Conjecture from the Ergodic Theory Point of View](https://arxiv.org/pdf/2009.04757)
- [Springer s00605-015-0808-6](https://link.springer.com/article/10.1007/s00605-015-0808-6)
- [The Möbius disjointness conjecture (ar5iv 1406.7243)](https://ar5iv.labs.arxiv.org/html/1406.7243)
- [arXiv 2202.09491](https://pdf.arxiv.org/pdf/2202.09491)
