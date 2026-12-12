# Sarnak's conjecture implies the Möbius function averages to zero against every periodic sequence

- Hypothesis: #98 Sarnak Mobius disjointness conjecture ([file](../../hypotheses/098-sarnak-mobius-disjointness-conjecture.md), [Lean](../../formal/H098.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [098-sarnak-s-conjecture-implies-the-m-bius-function-averages-to-try1.lean](098-sarnak-s-conjecture-implies-the-m-bius-function-averages-to-try1.lean)

## Result
Let `q ≥ 1` and let `a : ℕ → ℝ` be any sequence with `a (n + q) = a n` for all `n`. Then

`(1/N) ∑_{n<N} μ(n) a(n) → 0`.

Two special cases:
- **Arithmetic progressions.** Take `a` to be the indicator of `n ≡ r (mod q)`. Then `∑_{n<N, n ≡ r mod q} μ(n) = o(N)`. So the Möbius function has mean zero along every arithmetic progression.
- **Dirichlet characters.** Take `a` to be a real Dirichlet character `χ`. Then `∑_{n<N} μ(n)χ(n) = o(N)`.

## How it follows from the hypothesis
1. **Bounded cover numbers grow at rate zero.** Suppose `u n ≤ c < ∞` for all `n`. Then `log (u n) ≤ L` for a single real number `L`, so `log (u n) / n ≤ L / n` in `EReal`. Since `L / n → 0`, we get `limsup log (u n) / n ≤ 0` (`limsup_log_div_le_zero`).
2. **A finite set covers itself.** Let `X` be a finite space, `T` any map and `U` any entourage. `U` contains the diagonal, so all of `X` is a dynamical `(U, n)`-cover. This gives `coverMincard T univ U n ≤ |X|` (`mincard_le`).
3. Steps 1 and 2 together give `coverEntropyEntourage T univ U ≤ 0` for every entourage `U` (`entourage_le_zero`).
4. Taking the supremum over entourages gives entropy `≤ 0`. Mathlib proves that entropy is nonnegative on a nonempty set, so the entropy is exactly `0` (`coverEntropy_finite_eq_zero`).
5. **A system that encodes the period.** Let `X = {m ∈ ℕ : m < q}` with the metric it inherits from `ℕ`, and let `T m = (m + 1) mod q`. This `X` is finite and discrete. So it is compact, every map out of it is continuous, and by step 4 its entropy is zero.
6. By induction, `T^[n] 0 = n mod q` (`rot_iterate`). Periodicity then gives `a (T^[n] 0) = a (n mod q) = a n`.
7. Apply the hypothesis to the system `X`, the map `T`, the observable `m ↦ a m` and the starting point `0`. By step 6, the resulting average equals `(1/N) ∑ μ(n) a(n)` term by term.

## Why the hypothesis is needed
Take `q = 1`. The Result then says the Mertens function satisfies `M(N) = o(N)`, which is equivalent to the prime number theorem. For general `q` it is the Möbius form of the prime number theorem in arithmetic progressions. Proving this directly needs two things: the non-vanishing of `L(s, χ)` on the line `Re s = 1`, and a Tauberian argument. Mathlib does not supply either.

In this proof, all of the arithmetic comes from Sarnak's conjecture. The part proved by hand is only dynamical: a finite rotation has zero topological entropy and reproduces any periodic sequence.

```lean
open Filter Topology Finset

/-- The Möbius function is orthogonal (in Cesàro mean) to every periodic real sequence. -/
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
- **MATCH.** The English statement says the same thing as `Result`: for any q ≥ 1 and any real sequence with period q, (1/N)∑_{n<N} μ(n)a(n) → 0. Both special cases are correct uses of it. The indicator of a residue class is periodic, and so is a real Dirichlet character.
- **FROM_WILD.** This is a special case, so the answer is NO for two reasons.
  - (a) The truth of `Result` does not depend on the open conjecture. It is the Möbius form of the prime number theorem in arithmetic progressions, which is a classical theorem proved unconditionally (de la Vallée Poussin / Landau). Mathlib lacking the analytic input is a gap in the library, not an open problem.
  - (b) The hypothesis is used only by plugging in one trivial system: a finite cyclic rotation on q points, which has zero entropy, plus a periodic observable. Finite systems are the most basic examples in Sarnak's conjecture. Sarnak himself notes that the finite-X case is equivalent to PNT in arithmetic progressions, and that it is the "known" baseline case. The wild part of the hypothesis is the quantifier over all zero-entropy systems, especially uncountable or non-rigid ones, and the proof never touches it. The only original work is the dynamical bookkeeping (a finite rotation has zero topological entropy and T^[n] 0 = n mod q). That is just formalisation, not a new result.
- **NOVELTY.** The literature explicitly states that Möbius disjointness from periodic sequences is equivalent to PNT in APs (Dirichlet's theorem in its PNT form), and that this is the finite-system case of Sarnak's conjecture. Search used: "Sarnak Möbius disjointness periodic sequences prime number theorem arithmetic progressions special case".
- **Verdict:** not worth keeping as a result. At best it is a Lean sanity check that the `Hypothesis` formalisation is not vacuous. It does confirm that `coverEntropy` = 0 is satisfiable by finite systems and that the statement recovers PNT in APs.

Sources:
- [Arbitrarily slow decay in the Möbius disjointness conjecture (arXiv 2202.09491)](https://pdf.arxiv.org/pdf/2202.09491) / [ar5iv](https://ar5iv.labs.arxiv.org/html/2202.09491)
- [Digital functions along squares of primes (arXiv 2509.17474)](https://arxiv.org/pdf/2509.17474): Dirichlet PNT ⇔ periodic sequences are Möbius disjoint
- [Rigidity in dynamics and Möbius disjointness (arXiv 1905.13256)](https://ar5iv.arxiv.org/html/1905.13256)
- [arXiv 1810.07360](https://www.arxiv.org/pdf/1810.07360)
- [Ferenczi–Kułaga-Przymus–Lemańczyk survey, arXiv 1710.04039](https://arxiv.org/pdf/1710.04039): the hypothesis's own source; the finite-X case is equivalent to PNT in APs
