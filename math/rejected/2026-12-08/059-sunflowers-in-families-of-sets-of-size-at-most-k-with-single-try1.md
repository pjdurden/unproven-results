# Sunflowers in families of sets of size at most k, with single-exponential threshold

- Hypothesis: #59 Sunflower conjecture ([file](../../hypotheses/059-sunflower-conjecture.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [059-sunflowers-in-families-of-sets-of-size-at-most-k-with-single-try1.lean](059-sunflowers-in-families-of-sets-of-size-at-most-k-with-single-try1.lean)

## Result
For every r there is a constant D such that, for every k, any family of more than D^k distinct finite sets of naturals, each of size **at most** k (sizes may differ), contains r distinct sets that form a sunflower.

The classical Erdős–Rado argument gives a threshold that grows like k! in the uniform setting. It gives nothing better when sets of different sizes are mixed, because the sets of different sizes cannot be compared directly. This result says that mixing sizes up to k costs at most another exponential factor.

## How it follows from the hypothesis
1. Fix r. The hypothesis gives a constant C for this r. Set D = 2(C+1).
2. Elementary bound: k + 1 ≤ 2^k for every k (proved by induction). So (k+1)(C+1)^k ≤ 2^k (C+1)^k = D^k.
3. Take a family F of sets of size at most k with D^k < |F|. Every set has its size in {0, ..., k}, which has k+1 values. By step 2, (k+1)(C+1)^k < |F|.
4. Pigeonhole: some size y ≤ k has more than (C+1)^k members of F. Call this subfamily G; it is y-uniform.
5. Monotonicity of powers: C^y ≤ (C+1)^y ≤ (C+1)^k, because C ≤ C+1, C+1 ≥ 1 and y ≤ k. So C^y < |G|.
6. Apply the hypothesis to the y-uniform family G. It gives r distinct members of G forming a sunflower, and these lie in F.

The converse also holds, and is proved below: a k-uniform family is a family of sets of size at most k. So the Result is equivalent to the Hypothesis.

## Why the hypothesis is needed
The Result implies the Hypothesis (theorem `reverse`). Proving it outright would therefore prove the Erdős–Rado sunflower conjecture, which is open. The best unconditional bounds are superexponential in k (roughly (log k)^k-type), which is not of the form D^k. The hypothesis provides the single-exponential bound for each uniform layer. The pigeonhole and power estimates are what carry that bound over to the mixed-size setting.

```lean
/-- A family `S` of finite sets is a sunflower if every two distinct members
have the same intersection (the kernel `Y`). -/
def IsSunflowerFamily' (S : Finset (Finset ℕ)) : Prop :=
  ∃ Y : Finset ℕ, ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = Y

/-- Single-exponential sunflower bound for families of sets of size at most `k`. -/
def Result : Prop :=
  ∀ r : ℕ, ∃ D : ℕ, ∀ k : ℕ, ∀ F : Finset (Finset ℕ),
    (∀ A ∈ F, A.card ≤ k) → D ^ k < F.card →
      ∃ S : Finset (Finset ℕ), S ⊆ F ∧ S.card = r ∧ IsSunflowerFamily' S
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The "## Result" paragraph says exactly what `Result` says: for every r there is a D such that any family of more than D^k distinct finite sets of naturals, each of size ≤ k, contains r distinct sets forming a sunflower. But the surrounding text makes a false claim: that the classical Erdős–Rado argument "gives nothing better when sets of different sizes are mixed." In fact the Erdős–Rado lemma and its k!(r−1)^k bound were stated for sets of size **at most** k from the start. The same argument handles mixed sizes at no extra cost. The "(log k)^k-type" description of the best unconditional bound is roughly right: Alweiss–Lovett–Wu–Zhang, and Bell–Chueluecha–Warnke at (C r log k)^k. The formal statement matches; only the motivating text is wrong.
- **From the wild part.** The submission proves that Result implies the Hypothesis (`reverse`), so the two are equivalent. Result is the conjecture restated. Going from the uniform version to the "size ≤ k" version is a standard, routine reduction: pigeonhole on the k+1 possible sizes, then absorb k+1 ≤ 2^k into the constant. It adds no new mathematics. The hypothesis is used once, on one layer of the family, and the rest is bookkeeping.
- **Novelty.** The "at most k" form is the original Erdős–Rado formulation of the sunflower problem. Surveys state the conjecture in this form or treat it as interchangeable with the k-uniform form. Search: "sunflower lemma Erdős Rado 'at most k' elements family sets". Relevant sources:
  - [Wikipedia: Sunflower (mathematics)](https://Www.Wikipedia.org/wiki/Delta_lemma)
  - [The Story of Sunflowers (arXiv 2509.14790)](https://arxiv.org/pdf/2509.14790)
  - [Rao, Sunflower centennial notes](https://homes.cs.washington.edu/%7Eanuprao/pubs/SunflowerCentenial.pdf)
  - [Sunflowers: from soil to oil (ECCC 2022/005)](https://eccc.weizmann.ac.il/report/2022/005/download)
  - [Ihringer–Kupavskii, sunflowers in vector spaces (arXiv 2505.03671)](https://arxiv.org/pdf/2505.03671)
  - [Alweiss–Lovett–Wu–Zhang (arXiv 2009.09327)](https://arxiv.org/pdf/2009.09327)
- **Verdict:** not worth keeping. It is a known equivalent reformulation of the hypothesis, and its write-up gets the history wrong.
