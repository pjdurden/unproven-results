# Causally isomorphic copies of a system with Φ > 0 have identical experience

- Hypothesis: #96 Consciousness is integrated information ([file](../../hypotheses/096-consciousness-is-integrated-information.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [096-causally-isomorphic-copies-of-a-system-with-0-have-identical-try2.lean](096-causally-isomorphic-copies-of-a-system-with-0-have-identical-try2.lean)

## Result

Take a world, a system i with Φ > 0, and a system j that is a relabelled copy of i. Here "relabelled copy" means the same mechanisms and the same current state, with the elements renamed. Then j has experience. Its quantity of experience equals i's. Its quality of experience equals i's.

So in this model, IIT rules out "zombie twins" (a copy with no experience), "dimmer twins" (a copy with less experience) and "inverted twins" (a copy with a different quality). This holds even when the copy is described with a completely different numbering of its elements.

## How it follows from the hypothesis

1. Relabelling elements by `e : Fin n ≃ Fin m` gives a bijection of global states, `stEquiv e x = x ∘ e.symm`.
2. The transition probability matrix (TPM) is a product over elements. Reindexing that product along `e` shows that the TPM is unchanged by relabelling (`tpm_relabel`).
3. Reindexing the normalising sum over states along `stEquiv e` then gives the same invariance for the cause and effect repertoires (`cause_relabel`, `effect_relabel`).
4. A directed cut with sources `M` corresponds to the cut with sources `M.map e`. The noise-injecting sum, the number of sources, and the choice of targets all move with `e`. So the cut mechanisms correspond too (`cut_relabel`).
5. The intrinsic difference is a supremum over states, so it is unchanged by a bijection of states (`idiff_relabel`). Together with steps 3 and 4, each cut loses the same amount φ in the copy as in the original (`phiCut_iso`).
6. Mapping a set of sources along `e` is a bijection between the admissible cuts of the two systems. This step also uses n = m, which follows from comparing cardinalities. So the two infima over cuts range over the same set of values, and `bigPhi T = bigPhi S` (`bigPhi_iso`).
7. Now apply the hypothesis. By step 6, Φ(j) = Φ(i) > 0. The hypothesis at j makes j conscious with quantity Φ(j). The hypothesis at i gives quantity Φ(i), so the quantities are equal. The quality clause at i, applied to the isomorphism i ≅ j, gives quality j = quality i.

## Why the hypothesis is needed

The physical part of the argument, that Φ is unchanged by relabelling, is a fact about causal structure. It says nothing about experience. In the world `wNo`, every system is the self-loop with Φ > 0 and none has experience. That world is causally isomorphic to itself through the identity, yet the conscious part of Result fails. Only the hypothesis ties phenomenal facts to Φ.

It also takes both halves of the hypothesis, plus the invariance theorem. The quantity clause applied to i alone says nothing about j's experience. That needs Φ(j) > 0, which comes from step 6. The quality clause is used on an isomorphism that need not be the identity.

```lean
/-- Causal twins are phenomenal twins: if system `i` has positive integrated
information and system `j` is a relabelled copy of it, then `j` has experience,
of the same quantity and the same quality as `i`. -/
def Result (w : World) : Prop :=
  ∀ i j : ℕ, CausalIso (w.sys i) (w.sys j) → 0 < bigPhi (w.sys i) →
    w.conscious j ∧ w.quantity j = w.quantity i ∧ w.quality j = w.quality i
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: Verdict: not worth keeping. The Result restates the Hypothesis with one routine invariance lemma added.

1. **MATCH.** The English says a relabelled copy j of a system i with Φ > 0 is conscious, with the same quantity and the same quality. Result says exactly that: `conscious j ∧ quantity j = quantity i ∧ quality j = quality i`. One small looseness: "identical experience" is spelled out only as those three fields, but that is how the World models experience, so the English does not overclaim.

2. **FROM_WILD: NO.** The Hypothesis supplies almost all of the Result directly:
   - **Quality.** The Hypothesis itself says `CausalIso i j → quality j = quality i`. Result's quality part is that clause copied over.
   - **Quantity and consciousness.** These need only the Hypothesis applied to j, plus Φ(j) = Φ(i). That equality, Φ unchanged under relabelling elements (`bigPhi_iso`), is plain bookkeeping about sums, products, suprema and infima over finite sets. It is true of any quantity defined from the TPM, says nothing about IIT, and has no physics in it.
   - **What the wild part contributes.** Only the bare "Φ > 0 → conscious with quantity Φ" clause, applied to a second index. The "zombie / dimmer / inverted twin" framing makes it look deeper than it is. Because the quality clause already assumes invariance under causal isomorphism, the twin conclusion is put in by hand rather than derived.
   - **Witness worlds.** `wNo` only shows that some hypothesis is needed. It does not show that the IIT-specific content (integrated information, cuts, intrinsic difference) does any work. Any functionalist rule of the form "experience is determined by causal structure" gives the same Result, with Φ replaced by any invariant.

3. **NOVELTY: KNOWN.** That experience supervenes on cause–effect structure, so the same structure gives the same experience, is IIT's central identity postulate. IIT 4.0 says the Φ-structure accounts for every property of an experience "with no additional ingredients", with Φ as the quantity and the structure as the quality. Search: "integrated information theory identity thesis same cause-effect structure same experience invariance". Relabelling invariance of Φ is implicit in every IIT formulation (elements are unlabelled) and is not presented as a result anywhere. Sources:
   - [IIT 4.0 (arXiv 2212.14787)](https://arxiv.org/pdf/2212.14787)
   - [IIT 4.0 (PMC10581496)](https://pmc.ncbi.nlm.nih.gov/articles/10581496)
   - [System Integrated Information (PMC9955253)](https://www.ncbi.nlm.nih.gov/pmc/articles/PMC9955253/)
   - [Consciousness as Intrinsic Structure (arXiv 2608.11398)](https://arxiv.org/pdf/2608.11398)
   - [Wikipedia: IIT](https://en.wikipedia.org/wiki/Integrated_information_theory)
   - [arXiv 2510.25998](https://arxiv.org/pdf/2510.25998v4)
