# Relabelling the parts of an integrated system cannot change whether, how much, or what it experiences

- Hypothesis: #96 Consciousness is integrated information ([file](../../hypotheses/096-consciousness-is-integrated-information.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [096-relabelling-the-parts-of-an-integrated-system-cannot-change-try2.lean](096-relabelling-the-parts-of-an-integrated-system-cannot-change-try2.lean)

## Result

Take any world that satisfies IIT. Suppose system `i` has Φ > 0, and system `j` has the same causal structure as `i` up to relabelling its elements (same mechanisms, same current state). Then `j` is conscious, has exactly as much experience as `i`, and has the same quality of experience.

The hypothesis only ties each system's experience to that system's own Φ. Its quality clause says nothing about whether the twin is conscious or how much it experiences. Those two claims about `j` follow only because Φ, as defined in the frozen model, does not change under relabelling. That invariance is the main theorem proved here (`bigPhi_relabel`). It is a statement about the whole construction: TPMs, directed cuts with noise injection, cause and effect repertoires, intrinsic difference, and the minimum over admissible cuts.

## How it follows from the hypothesis

1. A relabelling `e : Fin S.n ≃ Fin T.n` gives a bijection of global states `x ↦ x ∘ e⁻¹` (`rl_states`).
2. The TPM product can be reindexed along `e`, so the TPMs match on relabelled states (`rl_tpm`). Sums over states also reindex (`rl_sum`). So the cause repertoire (with its normaliser) and the effect repertoire are carried over exactly (`rl_cause`, `rl_effect`).
3. A directed cut `M` maps to the cut `e(M)`. Membership, nonemptiness of the complement, the target set (including the one-element self-loop case) and the cardinality are all preserved. The noise-averaging sum inside the cut mechanism reindexes along the state bijection. So cut mechanisms match (`rl_cut`).
4. Intrinsic difference is a supremum over states, so it is unchanged by reindexing the states (`rl_iSup`, `rl_idiff`). So φ of each cut equals φ of its image cut (`rl_phiCut`).
5. `S.n = T.n`, so the "one element" clause agrees. That makes `M ↦ e(M)` a bijection between the admissible cuts of the two systems (`rl_finset`, `Equiv.subtypeEquiv`). Infima over matched families are equal (`rl_iInf`), so Φ(T) = Φ(S) (`bigPhi_relabel`).
6. Apply the hypothesis to `i`: quantity i = Φ(i), and its quality clause gives quality j = quality i. By step 5, Φ(j) = Φ(i) > 0, so the hypothesis also applies to `j`: `j` is conscious and quantity j = Φ(j) = Φ(i) = quantity i.

## Why the hypothesis is needed

The phenomenal fields of a world are free. In the world `wNo`, every system is the self-copying bit. Its Φ is at least log 2, yet nothing in that world is conscious. Taking `i = j = 0` with the identity relabelling breaks the Result.

```lean
/-- For any system with positive integrated information, every causally isomorphic
system (the same up to relabelling elements) is conscious, with the same quantity
and the same quality of experience. -/
def Result (w : World) : Prop :=
  ∀ i j : ℕ, CausalIso (w.sys i) (w.sys j) → 0 < bigPhi (w.sys i) →
    w.conscious j ∧ w.quantity j = w.quantity i ∧ w.quality j = w.quality i
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**Verdict: not worth keeping.** The result is a symmetry fact about the model plus a direct application of the hypothesis. The new-looking parts come from known maths, not from the wild claim.

**1. MATCH: NO.** The Result does say what the body text says. The two Result clauses about `j` (conscious, same quantity) are also not stated in the hypothesis and need the invariance lemma. The headline claims too much, though. "Relabelling … cannot change whether, how much, or what it experiences" leaves out two conditions: the world must satisfy IIT, and Φ must be greater than 0. If Φ = 0, the phenomenal fields are unconstrained, so relabelling *can* change whether a system has experience and how much. A world with two isomorphic Φ = 0 systems, one conscious and one not, breaks the headline but not the Result. The Result also only concludes things about `j`, not about `i` (`i` is conscious too, but the Result doesn't say so). Under "if unsure, NO", I answer NO.

**2. FROM_WILD: NO.** Break the Result into its three parts:
- **Quality equal:** this is the hypothesis's third clause applied as written. It is a restatement.
- **`j` conscious and quantity j = quantity i:** these follow from the hypothesis applied to `j` and to `i`, once `bigPhi_relabel` is in hand.
- **`bigPhi_relabel` (Φ is unchanged by relabelling):** this is pure maths about the model's own definitions. Every step reindexes along a bijection of the elements: TPM products, sums, suprema, infima, and the cut mapping M ↦ e(M). Any measure defined on an indexed structure without singling out particular indices has this invariance. It says nothing about consciousness.

So the hard work is a symmetry lemma about the modelling assumptions. The wild claim ("Φ > 0 means experience, and the quantity is Φ") is used only as a simple instantiation, applied twice and then chained with equalities. The `wNo` counterexample only shows that the phenomenal fields are free. It does not show that the result depends on anything substantive in IIT.

**3. NOVELTY: KNOWN.** It is standard that IIT's measures depend only on the causal structure (the TPM), up to relabelling the elements. That is how IIT's intrinsicality and composition postulates work, and how Φ software indexes elements. The isomorphism question itself is discussed at length in the literature. Hanson & Walker argue that a theory of consciousness *should* be invariant under isomorphisms, and that IIT is not invariant under a broader class: permuting the binary state labels in a functionally equivalent feed-forward rebuild. Permuting the elements, as done here, is the trivial case of that, and it holds by construction. I didn't find an explicit theorem stating it, but it is folklore and not a contribution.

Searches: "integrated information theory isomorphic systems same Φ same experience relabeling invariance".

Sources:
- [Hanson & Walker, IIT and Isomorphic Feed-Forward Philosophical Zombies (PMC)](https://www.ncbi.nlm.nih.gov/pmc/articles/PMC7514377/)
- [arXiv 1908.09621](https://arxiv.org/abs/1908.09621v2)
- [arXiv 2006.07390](https://arxiv.org/pdf/2006.07390v1)
- [Wikipedia: Integrated information theory](https://en.wikipedia.org/wiki/Integrated_information_theory)
