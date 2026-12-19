# Sunflower-free families of subsets of an n-set have size at most (n+1)·2^(n - n/a)

- Hypothesis: #59 Sunflower conjecture ([file](../../hypotheses/059-sunflower-conjecture.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [059-sunflower-free-families-of-subsets-of-an-n-set-have-size-at-try2.lean](059-sunflower-free-families-of-subsets-of-an-n-set-have-size-at-try2.lean)

## Result

For every r there is a positive integer a with the following property. Let n ≥ 0 and let F be any family of subsets of {0, ..., n-1}. The sets in F may have different sizes. If no r distinct members of F form a sunflower, then

2^(⌊n/a⌋) · |F| ≤ (n+1) · 2^n.

So |F| ≤ (n+1)·(2^(1-1/a))^n. That is exponentially smaller than 2^n, the number of all subsets of the n-set. This is the Erdős–Szemerédi form of the sunflower problem, and it holds here for every number of petals r. Without extra assumptions, the best known general bound improves on 2^n only by a factor of about exp(c√n).

## How it follows from the hypothesis

1. **Constant.** Fix r and take C from the Hypothesis. Put D = C+1. Then every k-uniform family with more than D^k members contains an r-sunflower. Set L = 2D, m = 2D+1 and a = L·m.
2. **Binomial lower bound (`choose_lower`).** If b+1 ≤ m and t·m ≤ k, then b^t ≤ C(k,t). The proof is by induction on t. It uses C(k,t+1)(t+1) = C(k,t)(k-t) and k-t ≥ b(t+1).
3. **Links stay sunflower-free (`link_bound`).** Fix a set X and a subfamily G ⊆ F whose members all contain X and have size |X|+t. Then |G| ≤ D^t. The map A ↦ A \ X is injective on G and produces t-sets. Suppose there were more than D^t of them. Then the Hypothesis gives an r-sunflower among them with some kernel Y. Adding X back to each petal gives r distinct members of F that form a sunflower with kernel Y ∪ X. That contradicts the assumption on F.
4. **Double count (`layer_count`).** Let G be the k-sets of F and let t ≤ k. Count the pairs (X, A) with A ∈ G, X ⊆ A and |X| = k-t. Each A contributes C(k,t) such X. There are C(n,k-t) ≤ 2^n possible X, and by step 3 each lies in at most D^t members of G. Hence |G|·C(k,t) ≤ 2^n·D^t.
5. **Large layers (k ≥ n/L).** Take t = ⌊k/m⌋. Step 2 with b = 2D gives (2D)^t ≤ C(k,t). Step 4 then gives |G|·2^t·D^t ≤ 2^n·D^t, so |G|·2^t ≤ 2^n. Also ⌊n/a⌋ = ⌊⌊n/L⌋/m⌋ ≤ t.
6. **Small layers (k < n/L).** The Hypothesis gives |G| ≤ D^k ≤ D^(n/L). So 2^(n/a)·|G| ≤ (2D)^(n/L) ≤ (2^L)^(n/L) ≤ 2^n, because 2D = L < 2^L.
7. **Sum over layers.** Every set in F has size at most n, so F splits into the n+1 layers k = 0, ..., n. Adding the bound 2^(n/a)·|G_k| ≤ 2^n over these layers gives the Result.

## Why the hypothesis is needed

The hard part is the middle layers, where k is about n/2. The known unconditional sunflower bounds have the form (C r log k)^k. Once k is about n/2 these are far larger than 2^n, so they say nothing about those layers.

Step 6 needs a bound on the k-th layer that is single-exponential in k, with a base that does not depend on k. Step 3 needs the same kind of bound for t-uniform links, with t linear in n. Only the Erdős–Rado conjecture supplies bounds of this kind.

Without it, the best known general bound is 2^n·exp(-c√n). The exponential saving in the Result is open for r ≥ 4. For r = 3 it was proved by Naslund and Sawin with the polynomial method, which Mathlib does not have.

The converse is not expected to hold. The Result is about dense families on a small ground set, and it gives no control over k-uniform families when n is much larger than k.

```lean
/-- Erdős–Szemerédi-type bound: for every `r` there is `a > 0` such that any family
of subsets of `{0, …, n-1}` with no `r`-sunflower has size at most
`(n+1) * 2^n / 2^(n/a)`, i.e. exponentially fewer than `2^n` sets. -/
def Result : Prop :=
  ∀ r : ℕ, ∃ a : ℕ, 0 < a ∧ ∀ n : ℕ, ∀ F : Finset (Finset ℕ),
    (∀ A ∈ F, A ⊆ Finset.range n) →
    (∀ S : Finset (Finset ℕ), S ⊆ F → S.card = r → ¬ IsSunflowerFamily S) →
    2 ^ (n / a) * F.card ≤ (n + 1) * 2 ^ n
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH.** The inequality shown in the English, 2^⌊n/a⌋·|F| ≤ (n+1)·2^n, matches the Lean Result. But the title and the "So" line say more than that. They claim |F| ≤ (n+1)·2^(n−n/a) = (n+1)·(2^(1−1/a))^n. The Result only gives (n+1)·2^(n−⌊n/a⌋), which can be up to a factor of 2 larger. The gap is easy to fix by changing a, but as written the English claims more than Result says. The status remarks are also wrong (see FROM_WILD below):
- "open for r ≥ 4"
- "only the Erdős–Rado conjecture supplies bounds of this kind"

**FROM_WILD.** Two separate problems:
1. **The Result appears to be proved without the hypothesis.** Bucić, He and Lee, "Proof of the Erdős–Szemerédi sunflower conjecture" (arXiv:2610.26686, submitted 19 Oct 2026), claim to prove for every k ≥ 3 that sunflower-free families in 2^[n] have size at most c_k^n with c_k < 2. That is exactly the Result, up to the polynomial factor and the parametrisation by a. Small r are trivial or already known: r = 3 is Naslund–Sawin. I did not check the proof, and the preprint is two months old and may not be peer-reviewed. Still, if it is correct, the Result follows from known mathematics and the Erdős–Rado conjecture is not needed.
2. **The implication itself is old.** It is a well-known remark from Erdős–Szemerédi (1978), made explicit in Deuber et al. (see the "Near-sunflowers" paper below), that Erdős–Rado implies Erdős–Szemerédi. The proof given here is the standard argument: take links, double-count, and split into small and large layers. So the hypothesis is used for real, but only to re-derive a classical consequence. That consequence is now (claimed to be) unconditional.

**NOVELTY.** The implication is classical, and the conclusion is now claimed unconditionally. Not worth keeping.

**Search.** One web search ("Erdős–Szemerédi 1978 sunflower conjecture implies … c^n c<2"), then I read the arXiv abstract page for 2610.26686.

Sources:
- [Bucić–He–Lee, Proof of the Erdős–Szemerédi sunflower conjecture (arXiv:2610.26686)](https://arxiv.org/abs/2610.26686)
- [Near-sunflowers and focal families (arXiv:2010.05992): Erdős–Rado ⇒ Erdős–Szemerédi](https://arxiv.org/pdf/2010.05992)
- [Odd-Sunflowers (arXiv:2310.16701): Naslund–Sawin μ < 2](https://arxiv.org/pdf/2310.16701)
- [Past and future of the cap set problem (arXiv:2408.02328)](https://arxiv.org/pdf/2408.02328)
- [Towards odd-sunflowers (arXiv:2406.18437)](https://arxiv.org/pdf/2406.18437)
- [Wikipedia: Sunflower (mathematics)](https://en.wikipedia.org/wiki/Sunflower_(mathematics))
