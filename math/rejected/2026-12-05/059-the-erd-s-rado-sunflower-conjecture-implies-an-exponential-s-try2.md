# The Erdős–Rado sunflower conjecture implies an exponential saving below 2^n for sunflower-free families

- Hypothesis: #59 Sunflower conjecture ([file](../../hypotheses/059-sunflower-conjecture.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [059-the-erd-s-rado-sunflower-conjecture-implies-an-exponential-s-try2.lean](059-the-erd-s-rado-sunflower-conjecture-implies-an-exponential-s-try2.lean)

## Result
For every r there is a constant M such that the following holds for every n. Let F be a family of subsets of {0, ..., n−1} with no r distinct members forming a sunflower. The sets in F may have any sizes. Then

|F|^(M+1) ≤ 2^(M·n + 2M + 2), so |F| ≤ 4 · 2^((M/(M+1))·n).

So for each r there is a fixed c < 2 such that every r-sunflower-free family of subsets of an n-element set has at most 4·c^n members. This is the Erdős–Szemerédi form of the weak sunflower problem.

## How it follows from the hypothesis
Take C from the hypothesis for r. Set E = C+2, M = 2E², j = ⌊n/(M+1)⌋ and m = 2Ej.

1. **Uniform bound (`unif_bound`).** Take an r-sunflower-free family in which every set has size k. It has at most (C+1)^k members. This is the hypothesis applied in contrapositive form.
2. **Links stay sunflower-free (`link_free`).** Fix a set T. Let G be a family of sets B such that each B is disjoint from T and each B ∪ T is in F. Then G is r-sunflower-free. The map B ↦ B ∪ T is injective on G. It sends a sunflower with kernel Y to a sunflower with kernel Y ∪ T.
3. **Small sets (`geom_le`).** Sort the members of size less than m into layers by size. Step 1 bounds each layer, so there are at most Σ_{i<m}(C+1)^i ≤ E^m ≤ 2^{E·m} small members. Since E·m + j = (M+1)·j ≤ n, this is at most 2^{n−j}.
4. **Large sets, by double counting.** Count the pairs (A, B) with A in F, |A| ≥ m, B ⊆ A and |B| = j.
   - Each such A gives at least C(m, j) ≥ (2E)^j pairs. The inequality C(qj, j) ≥ q^j (`pow_le_choose_mul`) is proved by induction. The induction uses the identity (t+1)·C(t, j) = C(t+1, j+1)·(j+1), which is itself proved from Pascal's rule (`succ_mul_choose'`).
   - Group the pairs by T = A \ B. Within one group the map (A, B) ↦ B is injective. Its image is a j-uniform link as in step 2, so by step 1 each group has at most (C+1)^j ≤ E^j pairs.
   - T ranges over at most 2^n sets. So (number of large members)·2^j·E^j ≤ 2^n·E^j, which gives at most 2^{n−j} large members.
5. **Combining.** Steps 3 and 4 give |F|·2^j ≤ 2^{n+1}. Raise both sides to the power M+1 and use n ≤ (M+1)j + M. This gives the stated bound.

## Why the hypothesis is needed
Step 4 applies the sunflower bound to links of size j ≈ n/(M+1), and j grows linearly with n. The saving needs the link bound E^j to be single-exponential, so that the binomial count (2E)^j beats it by a factor of 2^j. The unconditional Erdős–Rado bound grows like j!·(r−1)^j. That is superexponential in j, so the same argument gives nothing below 2^n. Unconditional savings of this kind for general r need quite different methods.

```lean
/-- Erdős–Szemerédi type bound: for every `r` there is `M` such that every family of
subsets of `{0, …, n-1}` (of arbitrary sizes) with no `r` distinct members forming a
sunflower has at most `4 · 2^(M n / (M+1))` members, i.e. exponentially fewer than `2^n`. -/
def Result : Prop :=
  ∀ r : ℕ, ∃ M : ℕ, ∀ n : ℕ, ∀ F : Finset (Finset ℕ),
    (∀ A ∈ F, A ⊆ Finset.range n) →
    (∀ S ⊆ F, S.card = r → ¬ IsSunflowerFamily S) →
      F.card ^ (M + 1) ≤ 2 ^ (M * n + 2 * M + 2)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The Lean statement `F.card^(M+1) ≤ 2^(M·n + 2M + 2)` is the same as the English bound |F| ≤ 4·2^{Mn/(M+1)}. Both allow sets of any size inside range n, and both use the same definition of r distinct sets forming a sunflower. The cases r ≤ 2 hold trivially or vacuously and do no harm. The English claims nothing beyond the Lean statement. One quibble: the last paragraph says unconditional savings "need quite different methods". That reads as if the problem is still open, which is out of date (see below). It is commentary, not part of the claim.
- **From the wild part: no, for two reasons.**
  - **The implication is classical.** Erdős and Szemerédi showed in 1978 that the Erdős–Rado sunflower conjecture implies the c^n (c < 2) bound for sunflower-free families of subsets of [n]. I didn't fetch a source for the 1978 paper; I'm citing it from memory, and the Bucić–He–Lee abstract I read doesn't mention it. The double-counting argument over links given here is essentially that classical deduction, so the "conditional" result was already in the literature.
  - **The conclusion now appears to be proved without the hypothesis.** arXiv:2610.26686, "Proof of the Erdős–Szemerédi sunflower conjecture" by Matija Bucić, Fankang He and Hyunwoo Lee (19 Oct 2026), says in its abstract: "We prove the conjecture for every k ≥ 3." It gives |F| ≤ c_k^n with c_k < 2 for n ≥ k−1. Any c_k < 2 is at most 2^{M/(M+1)} for large enough M. For small n the trivial bound |F| ≤ 2^n already satisfies the stated inequality when n ≤ 2M+2. So `Result` follows from that theorem with no use of the Erdős–Rado conjecture, and the case k = 3 already followed from earlier cap-set work.
  - **Caveats.** This is a recent preprint, and I don't know whether it has been independently checked. But even if it turned out to be wrong, the implication itself is still the classical Erdős–Szemerédi one. The hypothesis is used for real in the proof, but the result does not depend on the wild part in any new way.
- **Verdict:** not worth keeping. The implication is a classical, textbook-level fact, and its conclusion now seems to be an unconditional theorem.
- **Searches:** "Erdős–Szemerédi sunflower conjecture implies … c^n"; I also fetched the arXiv abstract page and the MathWorld entry. MathWorld says the Erdős–Szemerédi conjecture has been resolved (citing Bucić et al. 2026) and that this "does not settle the uniform conjecture".

Sources:
- [arXiv:2610.26686 – Proof of the Erdős–Szemerédi sunflower conjecture](https://arxiv.org/abs/2610.26686)
- [MathWorld – Sunflower Conjecture](https://mathworld.wolfram.com/SunflowerConjecture.html)
- [The Story of Sunflowers (arXiv 2509.14790)](https://arxiv.org/html/2509.14790v1)
- [Rao, Sunflower centennial survey](https://homes.cs.washington.edu/%7Eanuprao/pubs/SunflowerCentenial.pdf)
- [Wikipedia – Sunflower (mathematics)](https://Www.Wikipedia.org/wiki/Delta_lemma)
