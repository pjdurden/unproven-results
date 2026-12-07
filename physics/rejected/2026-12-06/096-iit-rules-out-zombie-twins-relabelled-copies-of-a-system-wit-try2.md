# IIT rules out zombie twins: relabelled copies of a system with Φ > 0 have the same existence, quantity and quality of experience

- Hypothesis: #96 Consciousness is integrated information ([file](../../hypotheses/096-consciousness-is-integrated-information.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [096-iit-rules-out-zombie-twins-relabelled-copies-of-a-system-wit-try2.lean](096-iit-rules-out-zombie-twins-relabelled-copies-of-a-system-wit-try2.lean)

## Result
Take any world where the hypothesis holds. Suppose system `i` has Φ > 0, and system `j` is causally isomorphic to it, meaning it is the same system with its elements relabelled (mechanisms and current state included). Then system `j` has experience, its quantity of experience equals that of `i`, and its quality equals that of `i`.

The hypothesis states the quality part directly. It says nothing directly about the existence or the amount of experience in an isomorphic copy. Both of those follow because Φ, as defined here, turns out to be an exact invariant of causal structure. So under IIT a relabelled duplicate can never be a zombie, and it can never have a weaker experience than the original.

## How it follows from the hypothesis
1. A relabelling `e : Fin n ≃ Fin m` induces a bijection of global states, `stE e : x ↦ x ∘ e⁻¹`. It also induces a bijection of element subsets, `fsE e : M ↦ e(M)`.
2. Transition probabilities carry over: `tpm_T(x∘e⁻¹, y∘e⁻¹) = tpm_S(x, y)`. This holds because each element's factor is reindexed by `e` (`tpm_iso`). Summing over the state bijection makes the normalisers equal, so the cause and effect repertoires carry over too (`causeRep_iso`, `effectRep_iso`).
3. Directed cuts carry over: cutting `T` at `e(M)` gives exactly the relabelling of cutting `S` at `M` (`cutMech_iso`). To show this we check four things. The target set maps to the target set, complements stay nonempty, cardinalities match, and the noise average over the cut inputs is reindexed by the state bijection.
4. The intrinsic difference is a supremum over states, so it is unchanged when we reindex by the state bijection (`idiff_iso`). Therefore `phiCut T (e(M)) = phiCut S M` (`phiCut_iso`).
5. `M ↦ e(M)` is a bijection between admissible cuts. Nonemptiness and complement-nonemptiness are preserved, and `n = 1 ↔ m = 1` because `n = m`. So the two infima range over the same values, and `bigPhi T = bigPhi S` (`bigPhi_iso`).
6. Now use the hypothesis. Since Φ(j) = Φ(i) > 0, it applies to `j`: `j` is conscious and `quantity j = Φ(j) = Φ(i) = quantity i`. Applying it to `i` with the isomorphism gives `quality j = quality i`.

## Why the hypothesis is needed
The phenomenal facts in a `World` are free fields. Take the world in which every system is the self-copying element, only system 0 is conscious, and every quantity and quality is 0. Systems 0 and 1 are identical, so the identity map makes them causally isomorphic, and Φ > 0. Yet system 1 is not conscious, so `Result` fails. Only the hypothesis ties experience to Φ, and Step 5 then makes it transfer across isomorphic copies.

```lean
open Classical

/-- Under IIT, a causally isomorphic copy (a relabelling) of a system with positive
integrated information cannot be a zombie. It has experience, the same quantity of
experience, and the same quality. -/
def Result (w : World) : Prop :=
  ∀ i j : ℕ, CausalIso (w.sys i) (w.sys j) → 0 < bigPhi (w.sys i) →
    w.conscious j ∧ w.quantity j = w.quantity i ∧ w.quality j = w.quality i
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH.** The English claim matches `Result`. Result says that if j is causally isomorphic to i and Φ(i) > 0, then j is conscious, quantity j = quantity i, and quality j = quality i. The headline phrase "same existence" slightly overstates this, because Result only concludes that j is conscious and never states that i is. That does follow from the hypothesis, though, and the body text states the claim correctly. I count this as a match.

**FROM_WILD.** The result does not rest on the wild part of IIT. That part is the claim that simple circuits are slightly conscious, that feed-forward systems are not, and that Φ rather than function fixes experience. Result follows from three things:

- **Quality.** The hypothesis already contains the quality conclusion as an explicit clause, so that part restates the hypothesis.
- **Existence and quantity.** These come from instantiating the hypothesis at j and then applying `bigPhi_iso`.
- **`bigPhi_iso`.** This says Φ is unchanged when you rename the elements. It is a bookkeeping fact about the definitions (TPM, cut, idiff, inf over cuts), not physics. Any quantity built from a labelled causal graph without using the labels has this property.

So the only content beyond the hypothesis is a modelling symmetry, and the hypothesis itself is used in a trivial, instantiated way. Any theory of the form "experience is fixed by causal or functional structure" would give the same no-zombie-twins conclusion. The result says nothing distinctive about IIT. It is also weaker than the known debate. The notable isomorphism issue in the IIT literature is the reverse one: systems that are functionally isomorphic but causally different can get different Φ (Φ > 0 versus feed-forward Φ = 0). A trivial relabelling does not touch that. IIT 4.0 also already treats Φ and the cause–effect structure as intrinsic and independent of labels.

**NOVELTY.** Searched "integrated information theory isomorphic systems same experience invariance relabelling Phi zombie". Results:

- Hanson & Walker (2019), "Integrated Information Theory and Isomorphic Feed-Forward Philosophical Zombies". They argue that quantitative theories of consciousness must be invariant under isomorphism, and they point to where IIT fails that test.
- Marshall et al., "System Integrated Information" (IIT 4.0 formalism). It defines Φ intrinsically, so invariance under relabelling is built into the definition.

Verdict: not worth keeping. It is a restatement of the hypothesis plus a symmetry lemma.

Sources:
- [Hanson & Walker 2019, arXiv:1908.09621](https://arxiv.org/abs/1908.09621v2)
- [PMC7514377 (same paper)](https://www.ncbi.nlm.nih.gov/pmc/articles/PMC7514377/)
- [System Integrated Information (IIT 4.0), PMC9955253](https://www.ncbi.nlm.nih.gov/pmc/articles/PMC9955253/)
- [Wikipedia: Integrated information theory](https://en.wikipedia.org/wiki/Integrated_information_theory)
