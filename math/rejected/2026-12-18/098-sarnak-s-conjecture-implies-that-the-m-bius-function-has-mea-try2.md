# Sarnak's conjecture implies that the Möbius function has mean zero on every set of subexponential block complexity

- Hypothesis: #98 Sarnak Mobius disjointness conjecture ([file](../../hypotheses/098-sarnak-mobius-disjointness-conjecture.md), [Lean](../../formal/H098.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [098-sarnak-s-conjecture-implies-that-the-m-bius-function-has-mea-try2.lean](098-sarnak-s-conjecture-implies-that-the-m-bius-function-has-mea-try2.lean)

## Result

Let a : ℕ → {0,1} be a 0/1 sequence, the indicator of a set A ⊆ ℕ. Let p_a(L) be the number of distinct length-L blocks a(k), …, a(k+L−1) that occur in a. Suppose p_a grows subexponentially: for every r > 0, p_a(L) ≤ e^{rL} for all large L. Then

(1/N) ∑_{n<N, n∈A} μ(n) → 0.

The statement does not mention dynamics. It applies to every deterministic 0/1 sequence whose block complexity grows slowly, with no other structure assumed. For example, it covers arbitrary sequences with p_a(L) ≈ e^{√L}. For that class no unconditional cancellation result is known.

## How it follows from the hypothesis

1. Put the Cantor metric d(x,y) = 2^{-(first index where x and y differ)} on ℕ → Bool. It induces the product topology, so the space is compact.
2. The shift (σy)(i) = y(i+1) is continuous. Let X be the closure of the orbit {σ^k a}. X is closed, so it is compact, and σ maps X into itself. Let T be σ restricted to X.
3. The observable f(y) = [y(0) = 1] is continuous, and f(T^n a) = a(n).
4. Bounding the cover numbers. Fix an entourage U. Choose ε so that d < ε implies (x,y) ∈ U, and choose m with 2^{-m} < ε.
   - Take any y ∈ X. The orbit is dense in X, so the first n+m coordinates of y agree with those of some σ^k a. That prefix w is therefore a block of a.
   - For each block w, fix one place where it occurs in a. The orbit point starting there is the representative rep_w.
   - For every j < n, T^j(rep_w) and T^j y agree on their first m coordinates, so their distance is at most 2^{-m} < ε.
   - So y lies in the dynamical ball around rep_w, and coverMincard(U, n) ≤ p_a(n+m).
5. The entropy is zero. Fix r > 0. For large n, p_a(n+m) ≤ e^{(r/2)(n+m)} ≤ e^{rn}. So log(coverMincard)/n ≤ r, and the limsup is at most r. Since r > 0 was arbitrary, each coverEntropyEntourage is ≤ 0, and so is their supremum. X is nonempty, so the entropy is also ≥ 0. Hence it equals 0.
6. Apply the Hypothesis to (X, T, f, a). By step 3, the average it controls is exactly the Möbius sum over A.

## Why the hypothesis is needed

A 0/1 sequence has subexponential block complexity exactly when its orbit-closure subshift has zero topological entropy. So for {0,1}-valued observables on subshifts, this Result is Sarnak's conjecture in combinatorial form, and that case is open.

Unconditional results only cover sequences with extra structure. Examples are periodic sequences, nilsequences, horocycle flows, automatic sequences, and some rank-one or low-complexity systems. No known theorem gives o(N) cancellation of μ along an arbitrary zero-entropy 0/1 sequence. The prime number theorem, its versions in arithmetic progressions, and Davenport's estimate do not reach this class. The proof itself only builds the subshift and bounds its entropy; all of the number theory comes from the hypothesis.

```lean
open Filter Topology Finset

/-- Number of distinct blocks of length `L` occurring in the 0/1 sequence `a`. -/
def blockCount (a : ℕ → Bool) (L : ℕ) : ℕ :=
  Nat.card {w : Fin L → Bool // ∃ k : ℕ, ∀ i : Fin L, a (k + i.val) = w i}

/-- The Möbius function has mean zero along every 0/1 sequence of subexponential
block complexity. -/
def Result : Prop :=
  ∀ a : ℕ → Bool,
    (∀ r : ℝ, 0 < r → ∃ L₀ : ℕ, ∀ L ≥ L₀, (blockCount a L : ℝ) ≤ Real.exp (r * L)) →
    Tendsto
      (fun N : ℕ => (1 / (N : ℝ)) *
        ∑ n ∈ range N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * (if a n then (1 : ℝ) else 0))
      atTop (𝓝 0)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement matches the Lean `Result`. A 0/1 sequence `a` whose block count `p_a(L)` is at most `e^{rL}` for large `L`, for every `r > 0`, has `(1/N)∑_{n<N} μ(n)·[a(n)=1] → 0`. That is exactly the formal definition. The extra remarks in the write-up, such as the `e^{√L}` example and "no unconditional result known", are commentary and don't add anything to the claim.
- **From the hypothesis: no, it is a special case.** The derivation takes the Hypothesis with X = the orbit closure of `a` in the full 2-shift, T = the shift, and f = the 0th-coordinate indicator. Its only real content is that a sequence with subexponential block complexity generates a zero-entropy subshift. That is a textbook fact: the topological entropy of a subshift is lim (1/L)·log p(L). The write-up admits this in "Why the hypothesis is needed": "this Result is Sarnak's conjecture in combinatorial form", and all of the number theory comes from the hypothesis. So the Hypothesis is applied to one instance and the dynamics are rewritten in combinatorial terms. Nothing here goes beyond what the hypothesis already says.
- **Known.** Sarnak's original formulation is already this statement: μ is orthogonal to every "deterministic" sequence, i.e. one whose orbit closure has zero entropy. For 0/1 sequences, being deterministic is exactly having subexponential block complexity. It is also standard that every zero-entropy system has a zero-entropy subshift extension, so the conjecture reduces to subshifts. Both points are covered in the cited survey, Ferenczi–Kułaga-Przymus–Lemańczyk, "Sarnak's conjecture: what's new" (arXiv 1710.04039).
- **Searches run:** "Sarnak conjecture equivalent deterministic sequences zero entropy subshift block complexity subexponential Möbius". The results confirm the standard reduction to zero-entropy subshifts. None of them states the block-complexity version word for word, but the step from complexity to entropy is the elementary formula above.
- **Verdict:** a combinatorial restatement and special case of Sarnak's conjecture. Not worth keeping.

Sources:
- [Sarnak's conjecture: what's new (arXiv 1710.04039)](https://arxiv.org/pdf/1710.04039)
- [Reduction of Sarnak's conjecture to zero-entropy subshifts (arXiv 2006.07646)](https://arxiv.org/pdf/2006.07646v1)
- [Reducing the Sarnak Conjecture to Toeplitz systems (arXiv 1908.07554)](https://arxiv.org/pdf/1908.07554)
- [Substitutions and Möbius disjointness (arXiv 1507.01123)](https://arxiv.org/pdf/1507.01123)
- [arXiv 2202.09491](https://pdf.arxiv.org/pdf/2202.09491)
