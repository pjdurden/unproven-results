# Causal twins are phenomenal twins: under IIT, a relabelled copy of a system with Φ > 0 is conscious and has the same quantity and quality of experience

- Hypothesis: #96 Consciousness is integrated information ([file](../../hypotheses/096-consciousness-is-integrated-information.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [096-causal-twins-are-phenomenal-twins-under-iit-a-relabelled-cop-try3.lean](096-causal-twins-are-phenomenal-twins-under-iit-a-relabelled-cop-try3.lean)

## Result

Take any world that satisfies the hypothesis. Let systems i and j be causal twins, meaning j is i with its elements relabelled (same mechanisms, same current state). If i has positive integrated information, then:

- j also has experience;
- j's quantity of experience equals i's;
- j's quality equals i's.

So two such twins can never differ phenomenally. One cannot be a zombie twin of the other, and their qualities cannot be inverted.

## How it follows from the hypothesis

1. `relab e` is the bijection between global states that relabelling induces, `x ↦ x ∘ e⁻¹`. It turns the TPM of one system into the TPM of its twin (`tpm_relab`). The TPM is a product over elements, so this step reindexes the product along `e`.
2. Summing over prior states along `relab e` shows the cause repertoire carries over to the twin (`cause_relab`). The effect repertoire carries over directly (`effect_relab`).
3. Directed cuts carry over too. Cutting the twin with sources `e(M)` gives the relabelled image of cutting the original with sources `M` (`cut_relab`). This uses three facts:
   - which elements are targets depends only on whether `M` has a complement (`cutMech_eq`);
   - `|e(M)| = |M|`;
   - the noise average over inputs from `M` reindexes along `relab e`.
4. A supremum over states is unchanged by a bijection (`wiSup_equiv`). So each intrinsic difference, and with it each cut's φ, is the same for both twins (`phiCut_iso`).
5. `M ↦ e(M)` is a bijection between the admissible cuts of the two systems. It keeps M nonempty, keeps Mᶜ nonempty, and preserves n = 1. So the two infima agree, which gives Φ(twin) = Φ(original) (`bigPhi_iso`).
6. Apply the hypothesis twice. Φ(j) = Φ(i) > 0, so j has experience and quantity(j) = Φ(j). Likewise quantity(i) = Φ(i), so the two quantities are equal. The quality clause for i, applied to the twin j, gives quality(j) = quality(i).

## Why the hypothesis is needed

Without IIT, the phenomenal facts are free fields of a `World`. Take the world `wNo`: every system is the self-copying bit, which has Φ ≥ log 2 > 0, and no system has experience. Each system is its own causal twin through the identity relabelling. The Result would then make system 0 conscious, which is false in `wNo`. The bridge from "same causal structure" to "same experience" is exactly what IIT adds. Step 5 makes the bridge carry the quantity of experience and the fact of having experience at all, not only the quality.

```lean
/-- Causal twins are phenomenal twins: a relabelled copy of a system with positive
integrated information has experience, of the same quantity and the same quality. -/
def Result (w : World) : Prop :=
  ∀ i j : ℕ, CausalIso (w.sys i) (w.sys j) → 0 < bigPhi (w.sys i) →
    w.conscious j ∧ w.quantity j = w.quantity i ∧ w.quality j = w.quality i
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** Result says: if i ≅ j (relabelling) and Φ(i) > 0, then j is conscious, quantity(j) = quantity(i) and quality(j) = quality(i). The English says exactly this. "Relabelled copy" means the same mechanisms and the same current state, which is what `CausalIso` encodes. The direction is fine: Φ(i) > 0 is assumed and j is the copy. The added talk of "no zombie twin, no inverted qualia" is only a gloss and adds no new claim.
- **From the wild part.**
  - The quality conjunct is written into the Hypothesis word for word: the clause `∀ j, CausalIso (sys i) (sys j) → quality j = quality i`. That part of Result just restates an assumption.
  - The other two conjuncts (j conscious, equal quantities) come from applying the Hypothesis to j. That only needs Φ(j) = Φ(i). That equality is ordinary math: a function built from a product over elements, sums over states, a sup and an inf is unchanged when the elements are relabelled.
  - So Result is the Hypothesis plus a routine symmetry lemma. The `wNo` argument shows the Hypothesis is needed, but only as a definitional bridge, used in an instantiated way. Nothing about the physical model is learned. The content is "the Hypothesis assumed iso-invariance, and Φ is a relabelling-invariant functional."
  - One smaller gap: in the Hypothesis, quantity = Φ already carries over to any system with equal Φ. So the "same quantity" conjunct is immediate once Φ is shown to be invariant.
- **Novelty.**
  - IIT identifies an experience with the Φ-structure unfolded from the substrate's cause-effect structure ([Wikipedia: IIT](https://en.wikipedia.org/wiki/Integrated_information_theory); [IIT 4.0, arXiv 2212.14787](https://arxiv.org/pdf/2212.14787)). Under that identity, invariance under relabelling (graph isomorphism) of the substrate holds by construction and is treated as obvious in the literature.
  - The IIT 4.0 paper makes the stronger and more interesting point: systems with the same input-output behaviour, and even the same global state-transition diagram, can differ phenomenally. Isomorphic substrates being phenomenally identical is the trivial direction.
  - System-level φ as defined in [Entropy 2023, PMC9955253](https://www.ncbi.nlm.nih.gov/pmc/articles/PMC9955253/) / [arXiv 2212.14537](https://arxiv.org/pdf/2212.14537) is plainly a function of the TPM and state alone, so it is label-independent.
  - I found no paper that states the "causal twin" result as a theorem. That is because it is implicit in the definitions, not because it is new.
- **Verdict:** not worth keeping. The result is a symmetry lemma tacked onto a hypothesis that already assumes the main conclusion.

Searches: "integrated information theory isomorphic systems same experience Φ invariant relabeling cause-effect structure". Hits used: [IIT 4.0](https://arxiv.org/pdf/2212.14787), [System Integrated Information](https://www.ncbi.nlm.nih.gov/pmc/articles/PMC9955253/), [Wikipedia IIT](https://en.wikipedia.org/wiki/Integrated_information_theory).
