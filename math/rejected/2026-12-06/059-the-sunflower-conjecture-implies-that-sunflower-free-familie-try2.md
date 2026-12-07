# The sunflower conjecture implies that sunflower-free families of subsets are exponentially small

- Hypothesis: #59 Sunflower conjecture ([file](../../hypotheses/059-sunflower-conjecture.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [059-the-sunflower-conjecture-implies-that-sunflower-free-familie-try2.lean](059-the-sunflower-conjecture-implies-that-sunflower-free-familie-try2.lean)

## Result
For every r there is a positive integer c with the following property. Take any n and any family F of subsets of {0, ..., n-1} in which no r distinct members form a sunflower. Then |F| ≤ (n+1) · 2^(n - ⌊n/c⌋).

So a sunflower-free family of subsets of an n-set has at most about (2^(1-1/c))^n members. That is an exponentially small fraction of all 2^n subsets. This is the Erdős–Szemerédi form of the sunflower problem for r petals.

## How it follows from the hypothesis
1. **Uniform bound with base a power of two.** The hypothesis gives a constant C for r. Since C ≤ 2^C, every k-uniform family with no r-sunflower has at most 2^(L·k) members, where L = C (`sf_level`).
2. **Links stay sunflower-free.** Fix a set X and a k-uniform sunflower-free family G. Take the members of G that contain X and remove X from each. This gives a (k - |X|)-uniform family with the same number of members, and it has no r-sunflower. The reason is that if sets B_i formed a sunflower with kernel Y, then the sets B_i ∪ X would be distinct members of G forming a sunflower with kernel Y ∪ X (`sf_link_noSun`, `sf_link_card`, `sf_link_uniform`). By step 1, at most 2^(L·t) members of G contain a given X of size k - t.
3. **Double counting.** Count the pairs (X, A) with A in G, X ⊆ A and |X| = s. This gives |G| · C(k,s) ≤ C(n,s) · M, where M bounds the size of every link (`sf_double_count`).
4. **Binomial lower bound.** If (m+1)·t ≤ k, then m^t ≤ C(k,t). This follows from (k+1-t)^t ≤ k!/(k-t)! and t! ≤ t^t (`sf_pow_le_choose`).
5. **One level.** Put m = 2^(L+1) and c = L(m+1)+1, and let j = ⌊n/c⌋. Let G be the members of F with exactly k elements.
   - If L·k ≤ n - j, step 1 gives |G| ≤ 2^(n-j).
   - Otherwise, the choice of c forces t = ⌊k/(m+1)⌋ ≥ j. Apply steps 2 to 4 with s = k - t, and use C(n,s) ≤ 2^n. This gives |G| · 2^t · 2^(Lt) ≤ 2^n · 2^(Lt), so |G| ≤ 2^(n-t) ≤ 2^(n-j) (`sf_level_bound`).
6. **Sum over sizes.** Split F by set size into n+1 levels. Each level is sunflower-free and has at most 2^(n-j) members, so |F| ≤ (n+1) · 2^(n-j) (`main`).

## Why the hypothesis is needed
The unconditional bounds available are Erdős–Rado-type bounds of the form k!·(r-1)^k and the newer bounds of the form (C·r·log k)^k. If either one is put into the same averaging, the saving is only 2^(n - o(n)), not an exponential factor 2^(-δn). The exponential saving comes entirely from step 1, the single-exponential bound, which is used both for short sets and for the links.

Erdős and Szemerédi (1978) observed this implication. For r = 3, Naslund and Sawin later proved the conclusion unconditionally with the slice rank method. For r ≥ 4 the conclusion is not known unconditionally.

```lean
/-- `F` contains `r` distinct members forming a sunflower. -/
def HasSunflower (r : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∃ S : Finset (Finset ℕ), S ⊆ F ∧ S.card = r ∧ IsSunflowerFamily S

/-- For every `r` there is `c > 0` such that every family of subsets of
`{0, ..., n-1}` without an `r`-petal sunflower has at most
`(n+1) * 2^(n - n/c)` members. -/
def Result : Prop :=
  ∀ r : ℕ, ∃ c : ℕ, 0 < c ∧ ∀ n : ℕ, ∀ F : Finset (Finset ℕ),
    (∀ A ∈ F, A ⊆ Finset.range n) → ¬ HasSunflower r F →
      F.card ≤ (n + 1) * 2 ^ (n - n / c)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English bound (n+1)·2^(n−⌊n/c⌋) is the same as Result. It has the same quantifiers (∀r ∃c>0 ∀n ∀F ⊆ 2^[n], no r-sunflower), and the floor matches ℕ division. Small r cases are harmless. For r=0, ¬HasSunflower is false, so the statement holds vacuously. For r=1, F must be empty. For r=2, |F| ≤ 1. The Lean Hypothesis is a faithful statement of Erdős–Rado. The extra English remarks (Erdős–Szemerédi 1978, Naslund–Sawin for r=3) are commentary, not part of the claim.
- **From the wild part: NO.** The proof does use the single-exponential bound in a real way, for the uniform levels and the links. But Result is now known without the hypothesis:
  - Bucić, He and Lee, "Proof of the Erdős–Szemerédi sunflower conjecture", arXiv:2610.26686, posted 19 Oct 2026. The abstract says it proves the conjecture for every k ≥ 3. That is |F| ≤ c_k^n with c_k < 2 for sunflower-free F ⊆ 2^[n]. This gives Result directly: take c large enough that 2^(1−1/c) ≥ c_k.
  - It is still a v1 preprint and has not been peer reviewed.
  - The r=3 case was already proved unconditionally (Naslund–Sawin, via Ellenberg–Gijswijt).
  
  So Result follows from known mathematics (if the preprint holds up). The "Why the hypothesis is needed" section says r ≥ 4 is not known unconditionally. That is out of date.
- **Novelty: KNOWN.** The implication Erdős–Rado ⇒ Erdős–Szemerédi is classical. Erdős and Szemerédi noted it in 1978, Deuber et al. later made it explicit, and arXiv:2610.26686 says it was already mentioned in 1971. The Lean proof is a formalization of that standard averaging-over-links argument.
- **Verdict:** Not worth keeping as a "wild consequence." It is a classical implication, and its conclusion now has a claimed unconditional proof.
- **Searches:** "Erdős–Szemerédi sunflower conjecture implied by Erdős–Rado …". I also fetched the arXiv abstract page.

Sources:
- [Bucić–He–Lee, Proof of the Erdős–Szemerédi sunflower conjecture (arXiv:2610.26686)](https://arxiv.org/abs/2610.26686)
- [Near-sunflowers and focal families (arXiv:2010.05992)](https://arxiv.org/pdf/2010.05992)
- [Naslund–Sawin, Upper bounds for sunflower-free sets](https://cambridge.org/core/services/aop-cambridge-core/content/view/ED7A0DE48541FA919651E4533393CDD8/S2050509417000123a.pdf/upper_bounds_for_sunflowerfree_sets.pdf)
- [Alweiss–Lovett–Wu–Zhang, Improved bounds for the sunflower lemma](https://eccc.weizmann.ac.il/report/2019/110/download)
- [CWI notes on the ES sunflower conjecture](https://homepages.cwi.nl/%7Elex/files/ESsunflowerconjectureCarla.pdf)
