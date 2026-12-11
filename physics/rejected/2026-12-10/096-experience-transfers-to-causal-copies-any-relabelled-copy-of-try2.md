# Experience transfers to causal copies: any relabelled copy of a system with Φ > 0 is conscious, with the same quantity and quality

- Hypothesis: #96 Consciousness is integrated information ([file](../../hypotheses/096-consciousness-is-integrated-information.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [096-experience-transfers-to-causal-copies-any-relabelled-copy-of-try2.lean](096-experience-transfers-to-causal-copies-any-relabelled-copy-of-try2.lean)

## Result
Take a world that satisfies the hypothesis. Let system `i` have Φ > 0, and let system `j` be causally isomorphic to it. That means `j` is the same as `i` after relabelling its elements, in both its mechanisms and its current state. Then `j` has experience, its quantity of experience equals that of `i`, and its quality equals that of `i`.

The hypothesis only says directly that quality is shared by causal copies. It says nothing directly about whether a copy is conscious or how much experience it has. Those two facts come from a theorem about the measure: Φ itself is invariant under relabelling elements. That theorem has to be proved through the TPM, the directed cuts, the cause and effect repertoires, the intrinsic difference and the minimum over cuts.

## How it follows from the hypothesis
1. A relabelling `e : Fin m ≃ Fin n` induces a bijection `stEquiv e` of global states, `x ↦ x ∘ e⁻¹`.
2. (`tpm_relabel`) If the mechanisms correspond under `e`, then the TPMs agree on relabelled states. The proof reindexes the product over elements along `e`.
3. (`cause_relabel`, `effect_relabel`) The cause repertoire and the effect repertoire are preserved. For the cause repertoire, the normalising sum is reindexed along the state bijection.
4. (`compl_map_nonempty`, `cut_relabel`) A directed cut with sources `M` corresponds to the cut with sources `e(M)`. The two cuts have the same set of targets, the same number of sources, and the same averaging over noised inputs, so the cut mechanisms correspond.
5. (`idiff_relabel`) The intrinsic difference is a supremum over states, so it is unchanged when the states are permuted.
6. (`phiCut_relabel`) Steps 3 to 5 together give φ(T, e(M)) = φ(S, M) for every cut.
7. (`bigPhi_relabel`) The admissible cuts of S and T are in bijection, since n is preserved and nonemptiness is preserved. The minimum over cuts is therefore the same, so Φ(T) = Φ(S).
8. (`main`) Since Φ(j) = Φ(i) > 0, the hypothesis applies to `j` as well as to `i`. So `j` is conscious, quantity j = Φ(j) = Φ(i) = quantity i, and the quality clause for `i` gives quality j = quality i.

## Why the hypothesis is needed
The phenomenal fields are free. In the world `wNo`, every system is the self-loop, which has Φ > 0, and none of them is conscious. The self-loop is causally isomorphic to itself (the identity relabelling), yet the copy has no experience, so `Result` fails. The physical half of the argument (Φ is relabelling-invariant) holds in every world. It only becomes a statement about experience through the identity "quantity = Φ, and Φ > 0 means experience".

```lean
/-- Experience is invariant under causal isomorphism: any relabelled copy of a system
with nonzero integrated information has experience, with the same quantity and the
same quality as the original. -/
def Result (w : World) : Prop :=
  ∀ i j : ℕ, CausalIso (w.sys i) (w.sys j) → 0 < bigPhi (w.sys i) →
    w.conscious j ∧ w.quantity j = w.quantity i ∧ w.quality j = w.quality i
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English says that for a system i with Φ > 0 and a causally isomorphic system j, j is conscious, quantity j = quantity i, and quality j = quality i. `Result` says exactly that. It does not overclaim.
- **FROM_WILD (NO):**
  - **Quality is restated.** The clause "quality j = quality i under CausalIso" appears word for word in `Hypothesis`, so it adds nothing.
  - **The real work is Φ's relabelling symmetry.** The only substantive content is that Φ is unchanged when elements are relabelled. That is a fact about the modelling definitions (TPM, cuts, repertoires, sup/inf over finite index sets), and it holds in every world with no phenomenal assumptions. Any definition built from a sum or product over elements, or a sup/inf over states, would have this symmetry. It is bookkeeping.
  - **The hypothesis is only instantiated.** After that lemma, the hypothesis is applied once more, to j: Φ(j) > 0 gives "conscious j" and "quantity j = Φ(j) = Φ(i) = quantity i".
  - **The `wNo` argument doesn't help.** It only shows that the phenomenal fields are free, which is true of any bridge law. It does not show that the result depends on what is distinctive about IIT. "Isomorphic systems have the same experience" would follow from any hypothesis of the form "experience = F(physics)" with F relabelling-invariant: functionalism, a global-workspace variant, and so on. The content isn't specific to IIT.
  - **Overall:** this is a corollary of the hypothesis plus a symmetry of the definition. It is not a consequence of the wild claim.
- **NOVELTY (KNOWN):**
  - **IIT literature.** IIT's central identity is that experience *is* the cause–effect structure, so experience is determined by causal structure up to isomorphism. That makes the result built in by construction.
  - **Hanson & Walker (2019).** They discuss isomorphism invariance explicitly and argue that any quantitative theory of consciousness, IIT included, should be invariant under isomorphisms. Their counterexample works because it uses a different notion of isomorphism (relabelling binary state values) from the one formalised here (permuting elements). Permutation invariance of Φ in that sense is standard and implicit in the formalism.
  - **Searches:** one standard search, "integrated information theory isomorphic cause-effect structure same experience invariance relabeling".
- **Verdict:** not worth keeping. The result is a restatement plus a routine symmetry lemma, and the lemma is the only part needing effort while having nothing to do with the hypothesis.

Sources:
- [Hanson & Walker, IIT and Isomorphic Feed-Forward Philosophical Zombies (arXiv:1908.09621)](https://arxiv.org/pdf/1908.09621)
- [ar5iv version](https://ar5iv.labs.arxiv.org/html/1908.09621)
- [Integrated information theory – Wikipedia](https://en.wikipedia.org/wiki/Integrated_information_theory)
- [arXiv:2212.14787](https://arxiv.org/pdf/2212.14787v1)
- [arXiv:2510.25998](https://arxiv.org/pdf/2510.25998v2)
- [PMC 10581496](https://pmc.ncbi.nlm.nih.gov/articles/10581496)
- [arXiv:2609.35618](https://arxiv.org/pdf/2609.35618)
