# A minimal-rank Andrews-Curtis counterexample has no generator relator anywhere in its AC class

- Hypothesis: #34 Andrews-Curtis conjecture fails ([file](../../hypotheses/034-andrews-curtis-conjecture-fails.md), [Lean](../../formal/H034.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [034-a-minimal-rank-andrews-curtis-counterexample-has-no-generato-try2.lean](034-a-minimal-rank-andrews-curtis-counterexample-has-no-generato-try2.lean)

## Result
Suppose AC fails. Then there is a balanced presentation `r` of the trivial group on `n` generators with these properties:
- `r` cannot be reduced to the trivial presentation by AC moves.
- `n` is the least rank where AC fails: in every smaller rank, every balanced presentation of the trivial group can be reduced to the trivial presentation.
- No presentation that AC moves can reach from `r` has a relator equal to a free generator `x_j`.

So a counterexample of least rank cannot be "destabilised". No sequence of AC moves ever produces a relator that is a bare generator.

## How it follows from the hypothesis
1. AC moves keep the property of presenting the trivial group, because each old relator lies in the normal closure of the new relators (`ac_mem_of_step`, `presentsTrivial_of_reach`).
2. Suppose relator `j` equals `x_j` and `k ≠ j`. Let `MultOK k j w` mean that relator `k` can be right-multiplied by `w` using AC moves. The set of such `w` contains `x_j` and is closed under products, inverses and conjugation (`ms_of`, `ms_mul`, `ms_inv`, `ms_conj`).
3. Let `φ` be the endomorphism that sends `x_j` to the identity. Induction on free-group words shows that `w⁻¹ φ(w)` lies in that set for every `w` (`diff_mem`). Going through every position `k ≠ j` in turn, AC moves turn each relator `s k` into `φ(s k)` (`sweep`).
4. Let `π : F_n → F_{n-1}` send `x_j` to the identity and relabel the other generators. Let `ι` be the embedding through `succAbove j`. Then `ι ∘ π = φ` and `π ∘ ι = id`, and the projected tuple still normally generates `F_{n-1}` (`pt_proj`).
5. AC moves in rank `n-1` lift to rank `n` along `liftT j`. This map puts `x_j` back at position `j` and embeds the other relators by `ι` (`liftT_step`, `liftT_reach`). It sends the trivial presentation to the trivial presentation.
6. So if every rank `n-1` presentation of the trivial group reduces to the trivial presentation, then so does every rank `n` presentation with `s j = x_j` (`reduce`). If some relator `s i` equals `x_j`, one swap move puts it at position `j` (`reduce_any`).
7. The Hypothesis gives a counterexample, and `Nat.find` picks one of least rank, which gives the minimality property. Suppose some presentation reachable from it had a generator relator. Then steps 1 and 6 would show that the original presentation reduces to the trivial one, which is a contradiction.

## Why the hypothesis is needed
`Result` gives a presentation of the trivial group that AC moves cannot reduce to the trivial presentation, so `Result` implies `Hypothesis` (`reverse`). Proving `Result` without the hypothesis would therefore settle the open conjecture.

The new content is the reduction in steps 2 to 6. It shows that the hypothesis's witness, taken in least rank, never produces a generator relator anywhere in its AC class.

```lean
def Result : Prop :=
  ∃ n : ℕ, ∃ r : Fin n → FreeGroup (Fin n),
    PresentsTrivial r ∧ ¬ Relation.ReflTransGen ACStep r (fun i => FreeGroup.of i) ∧
    (∀ m < n, ∀ t : Fin m → FreeGroup (Fin m), PresentsTrivial t →
      Relation.ReflTransGen ACStep t (fun i => FreeGroup.of i)) ∧
    ∀ s : Fin n → FreeGroup (Fin n), Relation.ReflTransGen ACStep r s →
      ∀ i j : Fin n, s i ≠ FreeGroup.of j
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**MATCH.** The English claim says what `Result` says and no more. `Result` gives a witness `r` with three properties: it presents the trivial group, it is not AC-reducible to the trivial presentation, and n is the least rank where AC fails. For every s reachable from `r` and every i, j, s i ≠ `of j`. One wording caveat: the title says "no generator relator", but `Result` only excludes positive generators. That is harmless, because one inversion move turns an `of j⁻¹` relator into `of j`.

**FROM_WILD: no.** `Result` implies `Hypothesis` (`reverse`), and the proof derives `Result` from `Hypothesis`, so the two are equivalent. All the extra content is unconditional standard material, and none of it touches the wild part:
- (a) AC moves preserve presenting the trivial group.
- (b) The destabilization lemma: if a relator equals a generator xⱼ, AC moves can delete xⱼ from the other relators. The presentation then becomes a stabilization of a rank n−1 presentation.
- (c) `Nat.find` picks a least counterexample.

The hypothesis is used only to supply a witness for `Nat.find`. The statement amounts to "if AC fails, a minimal counterexample exists, and a known lemma rules out obvious destabilization for it." That is a restatement of the hypothesis plus folklore. It tells you nothing about AC that wasn't already implicit. Anyone searching for counterexamples (e.g. AK(3)-type searches) already works modulo this reduction. The Lean formalization of the reduction is decent engineering, but it is not a consequence of the wild hypothesis.

**NOVELTY.** One standard web search found no source stating this exact combined claim. The pieces are standard, though:
- Eliminating a generator that appears as a relator is an elementary Tietze/AC manipulation.
- Unstable vs. stable AC equivalence is a standard distinction in the literature (e.g. Lackenby 2606.06122; Ivanov 1606.08196).
- The literature on minimal potential counterexamples (AK(3) as the shortest, Havas–Ramsay) is framed modulo such reductions.

So I'd call it folklore rather than new. Verdict: not worth keeping as a "result from the hypothesis".

Searches: "Andrews-Curtis relator equal to generator eliminate generator stabilization minimal counterexample".

Sources:
- [arXiv 2606.06122 (Lackenby)](https://arxiv.org/html/2606.06122v1)
- [arXiv 1606.08196 (Ivanov)](https://arxiv.org/pdf/1606.08196)
- [arXiv math/0302080](https://arxiv.org/pdf/math/0302080)
- [Myasnikov et al., AC conjecture](https://web.stevens.edu/algebraic/alexeim/Publications/AC%20Conjecture/ac1.pdf)
- [arXiv 1103.1295 (Finitary AC)](https://arxiv.org/pdf/1103.1295)
- [Wikipedia: Andrews–Curtis conjecture](https://en.wikipedia.org/wiki/Andrews%E2%80%93Curtis_conjecture)
