# Erdős–Hajnal implies that H-free graphs can be covered by sublinearly many cliques and independent sets

- Hypothesis: #60 Erdos-Hajnal conjecture ([file](../../hypotheses/060-erdos-hajnal-conjecture.md), [Lean](../../formal/H060.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [060-erd-s-hajnal-implies-that-h-free-graphs-can-be-covered-by-su-try2.lean](060-erd-s-hajnal-implies-that-h-free-graphs-can-be-covered-by-su-try2.lean)

## Result
For every finite graph H there are constants ε > 0 and C > 0 with the following property. Let G be any graph on n vertices with no induced copy of H. Then G's vertices can be covered by at most C · n^(1-ε) sets, each of which is a clique or an independent set. In other words, the cochromatic number of H-free graphs is O(n^(1-ε)).

Without any restriction this number is Θ(n / log n), as random graphs show. So the result says that forbidding one induced pattern saves a polynomial factor in how many homogeneous pieces the whole vertex set needs. The hypothesis on its own only promises one large homogeneous set.

## How it follows from the hypothesis
1. **Transfer to induced subgraphs (`transfer`).** Take δ and c from the hypothesis for H. Let U be any vertex set of an H-free graph G on Fin n. Relabel U as Fin |U| and pull G back along this injection. The pulled-back graph is still H-free, because an induced copy of H in it composes with the embedding `Embedding.comap` into G. Applying the hypothesis gives a homogeneous set there, and mapping it back gives a set s ⊆ U that is homogeneous in G with |s| ≥ c·|U|^δ.
2. **Greedy peeling (`greedy`).** Fix a threshold t > 0. Use strong induction on |U| to show that U can be covered by at most |U|/(c·t^δ) + t homogeneous sets:
   - If |U| ≤ t, use singletons.
   - Otherwise, step 1 gives a homogeneous s ⊆ U with |s| ≥ c·|U|^δ ≥ c·t^δ > 0. Recurse on U \ s, which is strictly smaller. The extra set s costs 1, and |s|/(c·t^δ) ≥ 1 pays for it.
3. **Choosing the threshold (`main`).** Set t = n^(1/(1+δ)). Then t^δ = n^(δ/(1+δ)), so n/(c·t^δ) = n^(1/(1+δ))/c. The total is therefore at most (1/c + 1)·n^(1/(1+δ)) = C·n^(1-ε), where ε = δ/(1+δ) and C = 1/c + 1. The case n = 0 is handled by the empty cover.

## Why the hypothesis is needed
Without a forbidden induced subgraph, random graphs need about n/log n homogeneous sets. For a general H, no unconditional bound of the form n^(1-ε) is known. Pigeonhole shows that a cover with C·n^(1-ε) parts has a part of size at least n^ε/C. So proving this Result outright for every H would settle the Erdős–Hajnal conjecture. The proof uses the hypothesis on every induced subgraph that appears during peeling, at all the sizes from n down to t. That is what turns one polynomial homogeneous set into a cover of sublinear size.

```lean
/-- For every finite graph `H` there are `ε > 0` and `C > 0` such that the vertices
of every `n`-vertex graph with no induced `H` can be covered by at most `C * n^(1-ε)`
sets, each a clique or an independent set (sublinear cochromatic number). -/
def Result : Prop :=
  ∀ (k : ℕ) (H : SimpleGraph (Fin k)),
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), InducedFree H G →
        ∃ P : Finset (Finset (Fin n)), (∀ s ∈ P, IsHomogeneous G s) ∧
          (∀ v : Fin n, ∃ s ∈ P, v ∈ s) ∧ (P.card : ℝ) ≤ C * (n : ℝ) ^ (1 - ε)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**1. Match.** The English statement says what `Result` says: every induced-H-free graph on n vertices can be covered by at most C·n^(1−ε) cliques or independent sets, with ε, C > 0 depending only on H. The background remarks are also correct. The unrestricted value is Θ(n/log n): Ramsey peeling gives the upper bound and G(n,1/2) gives the lower bound. And pigeonhole does give back a homogeneous set of size n^ε/C.

**2. From the wild part: no, because the Result is just a restatement.** The writeup's own section "Why the hypothesis is needed" gives the reverse direction. A cover with C·n^(1−ε) parts has a part of size at least n^ε/C. So the Result implies the Hypothesis with δ = ε and c = 1/C, and the two are equivalent. The hypothesis is used for real (on every induced subgraph during peeling), not just for show. But proving "Erdős–Hajnal ⇒ an equivalent form of Erdős–Hajnal" adds no new consequence. The Result is as open as the conjecture and no stronger. The method is also routine: greedy peeling plus choosing a threshold, the same argument that gets the n/log n cochromatic bound from Ramsey. That fits the "restatement" exclusion, so the answer is NO.

**3. Novelty.** I'm fairly confident this equivalence is folklore and is stated in the literature, but my searches did not find a citation that confirms it. From memory, Fox–Pach (*Erdős–Hajnal-type results on intersection patterns of geometric objects*, Combinatorica 2008) note that Erdős–Hajnal is equivalent to H-free graphs having cochromatic number at most n^(1−ε). I could not check that wording here. Either way, the proof is a two-line standard argument.

Searches run:
- "Erdős–Hajnal conjecture equivalent cochromatic number n^{1-ε} partitioned into cliques and independent sets"
- "Fox Pach Erdős-Hajnal cochromatic number n^{1-ε} equivalent …"

Neither search turned up an explicit statement of the equivalence. They did confirm the background facts: the n/log n cochromatic bound and the Erdős–Hajnal statement.

**Verdict:** not worth keeping. It's a correct but trivial reformulation that's equivalent to the hypothesis itself.

Sources:
- [Erdős–Hajnal conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Erd%C5%91s%E2%80%93Hajnal_conjecture)
- [Cocoloring (Wikipedia)](https://en.wikipedia.org/wiki/Cocoloring)
- [Cochromatic Number (MathWorld)](https://mathworld.wolfram.com/CochromaticNumber.html)
- [On the difference between the chromatic and cochromatic number (arXiv 2408.02400)](https://arxiv.org/html/2408.02400v2)
- [Scott et al., Erdős–Hajnal survey/paper (Oxford)](https://people.maths.ox.ac.uk/~scott/Papers/erdoshajnal.pdf)
- [Excluding hooks and their complements (arXiv 1508.00634)](https://arxiv.org/pdf/1508.00634)
- [The Erdős–Hajnal property for paths (arXiv 2611.01963)](https://arxiv.org/pdf/2611.01963)
