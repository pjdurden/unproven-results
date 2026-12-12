# Under IIT, a relabelled copy of a system with positive Φ is conscious and has the same amount of experience

- Hypothesis: #96 Consciousness is integrated information ([file](../../hypotheses/096-consciousness-is-integrated-information.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [096-under-iit-a-relabelled-copy-of-a-system-with-positive-is-con-try3.lean](096-under-iit-a-relabelled-copy-of-a-system-with-positive-is-con-try3.lean)

## Result
Take any world that satisfies the hypothesis. Suppose system `i` has Φ > 0, and system `j` is causally isomorphic to it, meaning it is the same system with its elements renamed (mechanisms and current state carried along). Then `j` has experience, and it has exactly the same quantity of experience as `i`.

This is what the result says: in this model of IIT, a system cannot have a "zombie twin" with the same causal structure, and it cannot have a twin with more or less experience. The hypothesis does not say this directly. It speaks about consciousness and quantity only for systems whose own Φ is positive. It ties `j` to `i` only through quality. To get from `i` to `j`, you have to show that Φ itself does not change when elements are renamed.

## How it follows from the hypothesis
1. `relab e` turns a relabelling of elements `e : Fin n ≃ Fin m` into a bijection on global states, `x ↦ x ∘ e⁻¹`.
2. `tpm_relab`: if the mechanisms correspond under `e`, the transition matrices correspond: `tpmOf q (relab x) (relab y) = tpmOf p x y`. The proof reindexes the product over elements by `e`.
3. `cause_relab` and `effect_relab`: the cause and effect repertoires correspond. For the cause repertoire, the normalising sum over prior states is reindexed by `relab e`.
4. `map_compl_nonempty` and `cut_relab`: the directed cut with sources `M` in the original system corresponds to the cut with sources `e(M)` in the copy. The set of targets corresponds, whether it is the complement or the forced self-loop case. The noise-averaging sum is reindexed by `relab e`. The condition "z agrees with x outside M" corresponds, and `|e(M)| = |M|`. So the cut mechanisms meet the same relabelling condition as the original mechanisms.
5. `wsup_equiv` and `idiff_relab`: a supremum does not change when its index is reindexed by a bijection. So the intrinsic difference between corresponding repertoires is unchanged.
6. `phiCut_relab`: putting steps 3 to 5 together, φ of the cut `e(M)` in the copy equals φ of the cut `M` in the original.
7. `bigPhi_relab`: `e` gives `S.n = T.n`. `M ↦ e(M)` is a bijection between the admissible cuts of the two systems (nonempty, with a nonempty complement or a single element). `winf_equiv` reindexes the infimum. So Φ(T) = Φ(S).
8. `main`: suppose Φ(sys i) > 0 and sys i ≅ sys j. Step 7 gives Φ(sys j) = Φ(sys i) > 0. The hypothesis applied to `j` gives that `j` is conscious, with quantity Φ(sys j). The hypothesis applied to `i` gives quantity Φ(sys i). These two values are equal.

## Why the hypothesis is needed
Φ being invariant under relabelling is a fact about the physics alone. Whether a system has experience, and how much, are free fields of a `World`. Take the world `wNo`, where every system is the self-copying bit (Φ ≥ log 2 > 0) and none has experience. System 0 is causally isomorphic to itself through the identity relabelling, and its Φ is positive, but it is not conscious. So `Result` fails there. Only the claim that integrated information *is* experience links the phenomenal fields to Φ, and so passes the invariance from the physics to experience.

```lean
/-- Causal duplicates (relabelled copies) of a system with positive integrated
information have experience, and exactly the same amount of it. -/
def Result (w : World) : Prop :=
  ∀ i j : ℕ, CausalIso (w.sys i) (w.sys j) → 0 < bigPhi (w.sys i) →
    w.conscious j ∧ w.quantity j = w.quantity i
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim and `Result` say the same thing: if Φ(sys i) > 0 and sys j ≅ sys i, then j is conscious and quantity j = quantity i. The English adds no extra claim.
- **FROM_WILD.** The one non-trivial step is `bigPhi_relab`: Φ does not change when elements are renamed. That is ordinary math about relabelling a finite index set (products, sums and sup/inf over a bijection) and uses no part of the hypothesis. The hypothesis is then used only by plugging it in. It says experience exists and its quantity equals Φ, so a quantity defined from a relabelling-invariant number is itself invariant. Any theory that fixes "quantity" as a function of the TPM gives the same result, so the special IIT content (that Φ, rather than something else, is experience) does no work.
- **The result is close to a restatement.** The hypothesis already states the same isomorphism invariance for quality. The result carries it over to consciousness and quantity, and the only extra input is that Φ ignores element names. The proof's own "Why the hypothesis is needed" section shows the hypothesis only connects the free phenomenal fields to Φ. It never draws on the bold part of the claim, such as simple circuits being conscious or feed-forward systems not being conscious.
- **This is a weak, near-tautological corollary of the identity thesis plus a symmetry of the definitions.** Not worth keeping.
- **NOVELTY.** IIT defines experience as identical to the cause–effect (Φ-)structure, with Φ as its quantity. It follows at once that relabelled (isomorphic) substrates have the same experience and the same amount of it, and the IIT literature treats this as a standard part of the framework. I searched "integrated information theory isomorphic cause-effect structure same experience relabeling invariance Phi". None of the results states relabelling invariance word for word, but it follows directly from the identity thesis, and labels carry no intrinsic meaning in IIT.

Sources:
- [IIT 4.0 (arXiv 2212.14787)](https://arxiv.org/pdf/2212.14787)
- [Integrated information theory (Wikipedia)](https://en.wikipedia.org/wiki/Integrated_information_theory)
- [IEP: Integrated Information Theory of Consciousness](https://iep.utm.edu/integrated-information-theory-of-consciousness/)
- [PMC 10581496](https://pmc.ncbi.nlm.nih.gov/articles/10581496)
- [PyPhi (arXiv 1712.09644)](https://arxiv.org/pdf/1712.09644)
