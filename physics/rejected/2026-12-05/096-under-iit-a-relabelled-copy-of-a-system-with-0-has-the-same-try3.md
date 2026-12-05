# Under IIT, a relabelled copy of a system with Φ > 0 has the same experience

- Hypothesis: #96 Consciousness is integrated information ([file](../../hypotheses/096-consciousness-is-integrated-information.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [096-under-iit-a-relabelled-copy-of-a-system-with-0-has-the-same-try3.lean](096-under-iit-a-relabelled-copy-of-a-system-with-0-has-the-same-try3.lean)

## Result
Take any world where Tononi's identity holds. Suppose system i has nonzero integrated information. Then every system j that is causally isomorphic to i (the same elements, mechanisms and current state up to relabelling) has:

- experience,
- exactly the same amount of experience as i,
- exactly the same quality of experience as i.

So IIT rules out "absent qualia" and "fading qualia" among causal duplicates. The hypothesis only says what follows from j's own Φ. It never mentions i's experience when it talks about j. The link between the two systems comes from proving that the simplified Φ defined in the file does not change under relabelling. That needs every part of the construction to be compatible with relabelling: the TPM, both repertoires, the directed cuts with their one-element special case, the noise denominator 2^|M|, and the max/min structure.

## How it follows from the hypothesis
1. Relabelling elements with a bijection e between the element sets gives a bijection on global states, x ↦ x ∘ e⁻¹ (`relab`). Sums and suprema over states can be reindexed through it (`sum_relab`, `supComp`, `infComp`).
2. The transition probabilities are unchanged: tpm_T(x∘e⁻¹, y∘e⁻¹) = tpm_S(x, y). This holds because the product over elements reindexes through e (`tpm_relab`). So the cause repertoire (including its normalising sum) and the effect repertoire are unchanged (`cause_relab`, `effect_relab`).
3. Let M be a cut in S. Its image e(M) is a cut in T. The image of M's complement is the complement of e(M) (`compl_ne`, `tgt_iff`). The noise-averaging condition "z agrees with x outside M" moves across exactly (`cond_iff`), and |e(M)| = |M|. So the cut mechanisms also correspond (`cut_relab`).
4. The intrinsic difference is a supremum over states, so it is unchanged when both repertoires are relabelled (`idiff_relab`). Hence phiCut_T(e(M)) = phiCut_S(M) (`phiCut_iso`).
5. Cut admissibility carries over in both directions. This includes the one-element case, because e forces S.n = T.n (`fin_eq`). So M ↦ e(M) maps S's admissible cuts onto T's admissible cuts (`admMap`, `admMap_surj`). That gives Φ(T) = Φ(S) (`bigPhi_iso`).
6. Now suppose Φ(i) > 0 and j ≅ i. Step 5 gives Φ(j) = Φ(i) > 0. The Hypothesis applied to j gives that j has experience, with quantity Φ(j) = Φ(i). The Hypothesis applied to i gives quantity(i) = Φ(i), so the quantities are equal. The isomorphism clause for i gives quality(j) = quality(i).

## Why the hypothesis is needed
In the world `wNo`, every system is the self-copying bit and none has experience. The identity relabelling makes system 0 causally isomorphic to itself, and its Φ is positive (`selfLoop_phi_pos`). Yet it has no experience, so the Result fails. Without the identity claim, phenomenal facts are free fields, and even exact physical duplicates of a high-Φ system can be zombies.

```lean
/-- Organisational invariance under IIT: if system `i` has nonzero integrated
information, every causally isomorphic system `j` (a relabelled copy) has
experience, of the same quantity and the same quality as `i`. -/
def Result (w : World) : Prop :=
  ∀ i j : ℕ, CausalIso (w.sys i) (w.sys j) → 0 < bigPhi (w.sys i) →
    w.conscious j ∧ w.quantity j = w.quantity i ∧ w.quality j = w.quality i
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches `Result`. Both say that for any j causally isomorphic to i, where Φ(i) > 0, j is conscious, has the same quantity as i, and has the same quality as i. The extra lines about "absent/fading qualia" are commentary, not a stronger claim. One small overreach: in this formalisation "causally isomorphic" means equal up to relabelling (a literal duplicate of mechanisms and state). That is far narrower than the functional or organisational sense that absent/fading-qualia arguments are about. Chalmers-style fading qualia involves gradual replacement by different substrates, which this does not cover.
- **From the wild part: no.** The result has three parts.
  - **Quality:** written into `Hypothesis` by hand: `∀ j, CausalIso i j → quality j = quality i`. That third of the Result restates the assumption.
  - **Consciousness and quantity:** follow from applying the hypothesis to j once you know Φ(j) = Φ(i).
  - **The only real work** is `bigPhi_iso`: Φ is unchanged when elements are relabelled. That is a symmetry fact about a definition built from labelled sums, products and sup/inf. It is pure maths that holds for any sensible system-level measure, and it does not depend on whether Φ has anything to do with experience. The hypothesis is just plugged in: Hypothesis(j) plus Hypothesis(i) plus a relabelling lemma. The `wNo` counterexample only shows the hypothesis isn't vacuous; it doesn't show the Result says anything beyond it.
- **What it says physically.** "Exact copies of a conscious system are conscious in the same way" is the most basic consequence of any theory that identifies experience with intrinsic physical structure. IIT says this outright: IIT 4.0's explanatory identity equates experience with the unfolded Φ-structure, which is invariant under isomorphism by construction. It makes no testable prediction, and it doesn't touch the contested parts: feed-forward zombies, functionally equivalent systems with different wiring (Hanson & Walker), or panpsychist low-Φ circuits.
- **Novelty.** Invariance under isomorphism is standard in the IIT literature, and the debate there is about the harder, non-trivial version: functionally equivalent but causally different systems. Searched "integrated information theory organizational invariance causal structure same experience isomorphic systems".
- **Verdict:** not worth keeping. It is a restatement plus a routine symmetry lemma.

Sources:
- [IIT 4.0 (Albantakis et al., arXiv 2212.14787)](https://arxiv.org/pdf/2212.14787)
- [Hanson & Walker, arXiv 1908.09621](https://arxiv.org/abs/1908.09621v2)
- [Hanson & Walker, arXiv 2006.07390](https://arxiv.org/pdf/2006.07390v1)
- [Albantakis & Tononi 2019, Causal Composition](https://pmc.ncbi.nlm.nih.gov/articles/PMC7514321)
