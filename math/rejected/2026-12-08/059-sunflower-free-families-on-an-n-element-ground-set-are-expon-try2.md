# Sunflower-free families on an n-element ground set are exponentially sparse

- Hypothesis: #59 Sunflower conjecture ([file](../../hypotheses/059-sunflower-conjecture.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [059-sunflower-free-families-on-an-n-element-ground-set-are-expon-try2.lean](059-sunflower-free-families-on-an-n-element-ground-set-are-expon-try2.lean)

## Result

For every r there is a constant c > 0 with the following property. Let F be a family of subsets of {0, ..., n-1}, with members of any sizes. If no r distinct members of F form a sunflower, then

  |F| · 2^(⌊n/c⌋) ≤ c · (n+1) · 2^n.

So a family with no r-sunflower can only fill an exponentially small fraction of the 2^n subsets: roughly |F| ≤ poly(n) · (2^(1 - 1/c))^n. In this version of the problem, the size of the ground set limits the sets, not their sizes. Erdős and Szemerédi observed that a single-exponential uniform sunflower bound would give a bound of this kind. Here the implication is proved in full, from the uniform conjecture.

## How it follows from the hypothesis

1. **Uniform bound** (`uniform_bound`). The hypothesis for r gives a constant a. Since a < 2^a, every k-uniform family with no r-sunflower has at most a^k ≤ 2^(a·k) members.
2. **Links stay sunflower-free** (`link_free`, `link_card`). Fix a set T. Take the members of F that contain T and remove T from each. This removal is injective on those members. Suppose r of the trimmed sets formed a sunflower with kernel Y. Adding T back would give an r-sunflower in F with kernel Y ∪ T, which is impossible.
3. **Double counting** (`layer_bound`). Let G be the k-uniform layer of F and let s ≤ k. Count the pairs (T, A) with A ∈ G, T ⊆ A and |T| = k - s.
   - Each A contains C(k, s) such sets T.
   - For each T, the link of T is s-uniform and has no r-sunflower, so by steps 1 and 2 it has at most 2^(a·s) members.
   - There are C(n, k-s) ≤ 2^n choices of T.

   Together these give |G| · C(k, s) ≤ 2^n · 2^(a·s).
4. **Binomial lower bound** (`pow_le_choose'`). If (B+1)·s ≤ k, then B^s ≤ C(k, s). The proof is by induction, using C(k, s+1)·(s+1) = C(k, s)·(k-s).
5. **Choosing the constants** (`main`). Set B = 2^(a+1), c = a(B+1) + 1 and q = ⌊n/c⌋. For each layer k ≤ n there are two cases.
   - **Large layers, (B+1)q ≤ k.** Take s = q in step 3 and apply step 4. This gives |G| · 2^q · 2^(a·q) ≤ 2^n · 2^(a·q).
   - **Small layers, k < (B+1)q.** Step 1 gives |G| · 2^q ≤ 2^(a·k + q) ≤ 2^(c·q) ≤ 2^n.
6. **Summing.** There are n+1 layers. Adding the per-layer bounds from step 5 gives the result.

## Why the hypothesis is needed

The hypothesis is used twice: it bounds the small layers directly, and it bounds every s-uniform link inside the large layers. The saving factor 2^(-q) appears because C(k, s) ≥ (2C)^s beats the single-exponential bound C^s.

The best unconditional sunflower bounds grow faster than exponentially in k, of order (r log k)^k. If you put them into the same argument, the small-layer case fails once k is a constant fraction of n, and only a subexponential saving is left. For r = 3, an exponential bound on [n] is known unconditionally from the slice-rank method of Naslund and Sawin, but that is a different and much deeper argument. For r ≥ 4, no exponential saving is known unconditionally.

```lean
/-- `S` is a sunflower: all pairwise intersections of distinct members coincide. -/
def IsSunflowerFam (S : Finset (Finset ℕ)) : Prop :=
  ∃ Y : Finset ℕ, ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = Y

/-- `F` contains no `r` distinct members forming a sunflower. -/
def SunflowerFree (r : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∀ S ⊆ F, S.card = r → ¬ IsSunflowerFam S

/-- Weak sunflower property: an `r`-sunflower-free family of subsets of an
`n`-element set is an exponentially small fraction of all `2^n` subsets. -/
def Result : Prop :=
  ∀ r : ℕ, ∃ c : ℕ, 0 < c ∧ ∀ n : ℕ, ∀ F : Finset (Finset ℕ),
    F ⊆ (Finset.range n).powerset → SunflowerFree r F →
      F.card * 2 ^ (n / c) ≤ c * (n + 1) * 2 ^ n
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN

NOTES:
- **Match.** The English "Result" section says the same thing as the Lean `Result`. Both cover all r, families of sets of any size inside {0,…,n−1}, and the bound |F|·2^⌊n/c⌋ ≤ c(n+1)2^n. The small cases are vacuous or trivial in the same way in both versions:
  - For r=0, the empty set counts as a sunflower, so no family is 0-sunflower-free.
  - For r=1, the only allowed family is the empty one.
  - For r=2, the family has at most one member.

  The English does not claim anything beyond the Lean statement. One sentence in the commentary is out of date, though: "For r ≥ 4, no exponential saving is known unconditionally" (see the next point).
- **From the wild part.** The answer is NO, for two reasons.
  - **The implication is classical.** That the uniform sunflower conjecture gives an exponential saving on [n] is the Erdős–Szemerédi (1978) observation. The writeup admits this itself. The proof here is the standard argument: double counting over links, plus a split into large and small layers. A full formalisation is the only new part.
  - **The conclusion is now claimed without the hypothesis.** Bucić, He and Lee, "Proof of the Erdős–Szemerédi sunflower conjecture" (arXiv:2610.26686, 19 Oct 2026), say they prove that r-sunflower-free families on [n] have size at most c_r^n with c_r < 2, for every r ≥ 3. That gives `Result` with no sunflower hypothesis at all. I have only read the abstract; the preprint is recent and not yet peer reviewed. The r = 3 case was already known through Naslund–Sawin and the cap-set method. So `Result` no longer depends on the open Erdős–Rado conjecture. The deep hypothesis is being used to derive a weaker statement that now seems to be known unconditionally.
- **Novelty.** The implication is Erdős–Szemerédi (1978), and the conclusion is the Erdős–Szemerédi sunflower conjecture. That conjecture was proved for r = 3 by Naslund–Sawin (2016) and is now claimed for all r ≥ 3 by Bucić–He–Lee (2026).
- **Verdict.** Not worth keeping as a "consequence of a wild hypothesis". At most it is a Lean formalisation of a known reduction.
- **Searches:** "Erdős–Szemerédi sunflower conjecture sunflower-free family subsets of [n] at most (2-ε)^n r ≥ 4". I then fetched the arXiv abstract.

Sources:
- [arXiv:2610.26686 ,  Proof of the Erdős–Szemerédi sunflower conjecture](https://arxiv.org/abs/2610.26686)
- [arXiv:1606.09575 ,  Naslund–Sawin, Upper Bounds for Sunflower-Free Sets](https://arxiv.org/pdf/1606.09575)
- [CWI notes: Erdős–Szemerédi Sunflower conjecture](https://homepages.cwi.nl/~lex/files/ESsunflowerconjectureCarla.pdf)
- [arXiv:1411.4692 ,  Sunflowers and Testing Triangle-Freeness of Functions](https://arxiv.org/pdf/1411.4692)
