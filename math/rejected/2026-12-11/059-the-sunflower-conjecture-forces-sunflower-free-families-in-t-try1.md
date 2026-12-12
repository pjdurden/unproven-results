# The sunflower conjecture forces sunflower-free families in the n-cube to have size below (2 - ε)^n

- Hypothesis: #59 Sunflower conjecture ([file](../../hypotheses/059-sunflower-conjecture.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [059-the-sunflower-conjecture-forces-sunflower-free-families-in-t-try1.lean](059-the-sunflower-conjecture-forces-sunflower-free-families-in-t-try1.lean)

## Result

For every r there is an integer M ≥ 1 with this property. Let F be a family of subsets of {0, ..., n-1}, with sets of any sizes, in which no r distinct members form a sunflower. Then

|F| · 2^⌊n/M⌋ ≤ 2^(n+1).

So |F| ≤ 2 · (2^(1 - 1/M))^n. The base is strictly below 2. In other words, r-sunflower-free families fill only an exponentially small fraction of the Boolean cube. This is the Erdős–Szemerédi form of the problem: it bounds families with no restriction on set size inside an n-element ground set, instead of k-uniform families.

## How it follows from the hypothesis

1. **Uniform bound (`uniform_bound`).** Fix r and take C from the hypothesis. Set D = C + 2, so D ≥ 2. Then every r-sunflower-free family of k-sets has at most D^k members.
2. **Links stay sunflower-free (`link_bound`).** Fix a set D0 and a number s. Consider the members A of F with D0 ⊆ A and |A \ D0| = s. The map A ↦ A \ D0 is one-to-one on these sets, and every image has size s. Suppose r of the images formed a sunflower with kernel Y. Adding D0 back to each would give r distinct members of F forming a sunflower with kernel Y ∪ D0, which is impossible. So there are at most D^s such members.
3. **Counting the sets D0 inside a given A (`fiber_count`).** If A ⊆ [n], the number of D0 ⊆ [n] with D0 ⊆ A and |A \ D0| = s is C(|A|, s). This follows from the bijection D0 ↔ A \ D0 onto the s-subsets of A.
4. **Double counting (`double_count`).** Count the pairs (D0, A) in two ways: by A using step 3, and by D0 using step 2. This gives Σ_{A∈F} C(|A|, s) ≤ 2^n · D^s.
5. **Binomial lower bound (`choose_mul_ge`).** m^s ≤ C(ms, s). The proof is by induction. The Vandermonde identity gives C(ms + m, s + 1) ≥ C(ms, s) · m.
6. **Small sets (`small_bound`).** Apply step 1 to each size layer. The members of F of size below T number at most Σ_{a<T} D^a ≤ D^T.
7. **Large sets (inside `core`).** Take s = q and T = 2Dq. Each member with |A| ≥ T has C(|A|, q) ≥ C(2Dq, q) ≥ (2D)^q. With step 4 this gives #large · 2^q · D^q ≤ 2^n · D^q, so #large · 2^q ≤ 2^n.
8. **Choosing the parameters (`core`, `main`).** Take M = 2D² + 1 and q = ⌊n/M⌋. Since D ≤ 2^D, we get D^(2Dq) · 2^q ≤ 2^(Mq) ≤ 2^n. Adding the two parts gives |F| · 2^q ≤ 2^n + 2^n = 2^(n+1).

## Why the hypothesis is needed

The whole argument rests on step 1. It needs a single-exponential bound D^k on uniform sunflower-free families, applied to every link at once. Without the hypothesis, the best elementary bound has the form k!·c^k (Erdős–Rado). With that bound a link of size s gets s!·c^s, which swamps the gain (2D)^s from the binomial coefficient. That route only shows |F| = 2^n · e^(-Ω(√n)), not a base below 2.

For r = 3, Naslund and Sawin reached a bound of this shape by a different method, the slice-rank polynomial method, which Mathlib does not contain. The result here covers every r and comes from the hypothesis by elementary double counting.

```lean
/-- `F` contains no `r` distinct members forming a sunflower. -/
def SunflowerFree (r : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∀ S : Finset (Finset ℕ), S ⊆ F → S.card = r → ¬ IsSunflowerFamily S

/-- Sunflower-free families of subsets of an `n`-element set have size at most
`2^(n+1) / 2^(n / M)`, i.e. exponentially smaller than `2^n`. -/
def Result : Prop :=
  ∀ r : ℕ, ∃ M : ℕ, 0 < M ∧ ∀ n : ℕ, ∀ F : Finset (Finset ℕ),
    (∀ A ∈ F, A ⊆ Finset.range n) → SunflowerFree r F →
      F.card * 2 ^ (n / M) ≤ 2 ^ (n + 1)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English statement matches `Result` exactly: for every r there is an M ≥ 1 such that every r-sunflower-free family F of subsets of {0,…,n−1} satisfies |F|·2^⌊n/M⌋ ≤ 2^(n+1). The small cases cause no trouble. When r = 0, the empty S is a sunflower, so no family is sunflower-free and the statement holds vacuously. When r = 1 or 2, F has at most 1 member. `Hypothesis` is a faithful statement of Erdős–Rado. The title claim "below (2−ε)^n" carries an extra factor of 2, which is harmless.
- **FROM_WILD: NO, on two counts.**
  (a) The derivation is the classical one. Erdős and Szemerédi (1978) showed that the Erdős–Rado sunflower conjecture implies their own conjecture: families in 2^[n] with no r-sunflower have size at most c_r^n with c_r < 2. The link double count plus the binomial gain is essentially their argument. So the hypothesis is used for real, but the implication is not new. Deuber et al. (arXiv 2010.05992) state the connection explicitly.
  (b) `Result` now appears to follow from known mathematics without any hypothesis. Bucić, He and Lee, "Proof of the Erdős–Szemerédi sunflower conjecture" (arXiv:2610.26686, 19 Oct 2026), claim it for every k ≥ 3 with a bound of the form 3(2−1/(16k³))^n. I only read the abstract, and this is a recent preprint that has not been refereed. Even so, a claimed proof that needs no hypothesis means `Result` does not rest on the wild part. Before this preprint, r = 3 was already known from cap-set results (Ellenberg–Gijswijt and Croot–Lev–Pach via Alon–Shpilka–Umans; Naslund–Sawin), and r ≤ 2 is trivial.
- The write-up says that for r ≥ 4 only the hypothesis gives this result. That is now out of date, and it never cites Erdős–Szemerédi 1978 as the source of the implication.
- **Verdict:** a correct Lean formalization of a known 1978 implication, whose conclusion has a claimed unconditional proof as of Oct 2026. It might be worth keeping as a Mathlib formalization exercise. It is not worth keeping as a new consequence of the hypothesis.
- **Search:** one web search on the Erdős–Szemerédi 1978 implication and the (2−ε)^n bound, then the arXiv abstract page for 2610.26686.

Sources:
- [arXiv 2610.26686 – Proof of the Erdős–Szemerédi sunflower conjecture](https://arxiv.org/abs/2610.26686)
- [MathWorld – Erdős–Szemerédi Sunflower Conjecture](https://mathworld.wolfram.com/Erdos-SzemerediSunflowerConjecture.html)
- [arXiv 2010.05992 – Near-sunflowers and focal families](https://arxiv.org/pdf/2010.05992)
- [arXiv 2211.17150 – Cutting corners](https://arxiv.org/pdf/2211.17150)
- [arXiv 2406.18437 – Towards odd-sunflowers](https://arxiv.org/pdf/2406.18437)
- [ECCC 2019/110 – Improved bounds for the sunflower lemma](https://eccc.weizmann.ac.il/report/2019/110/download)
- [NSF PAR 10498649](https://par.nsf.gov/servlets/purl/10498649)
