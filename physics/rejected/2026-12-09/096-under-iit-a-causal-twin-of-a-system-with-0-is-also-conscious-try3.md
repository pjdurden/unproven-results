# Under IIT a causal twin of a system with Φ > 0 is also conscious, with the same quantity and quality

- Hypothesis: #96 Consciousness is integrated information ([file](../../hypotheses/096-consciousness-is-integrated-information.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [096-under-iit-a-causal-twin-of-a-system-with-0-is-also-conscious-try3.lean](096-under-iit-a-causal-twin-of-a-system-with-0-is-also-conscious-try3.lean)

## Result

Take any world that satisfies the hypothesis. Suppose system `j` is a causal twin of system `i`: it is the same system with its elements relabelled, in the corresponding state. If `i` has Φ > 0, then:

- `j` has experience,
- `j` has exactly as much experience as `i`,
- `j` has the same quality of experience as `i`.

So once the hypothesis holds, "zombie twins" cannot exist. No relabelled copy of a system with Φ > 0 can lack experience or have less of it. The quality clause alone does not give this. It only says that twins share their quality. Who has experience at all, and how much, depends on each system's own Φ. The proof therefore has to show that Φ, as defined through directed cuts, causal marginalisation and repertoires, is the same for any two systems that differ only by a relabelling.

## How it follows from the hypothesis

1. **Relabelling states.** A relabelling `e : Fin n ≃ Fin m` turns each state `x` into `x ∘ e⁻¹`. This is a bijection on global states (`stEW`), so sums over states can be reindexed (`sumReindexW`).
2. **The transition matrix is preserved.** If `q (e i) (x ∘ e⁻¹) = p i x`, then `tpmOf q (x∘e⁻¹) (y∘e⁻¹) = tpmOf p x y`. This holds because the product over elements reindexes along `e` (`tpmIsoW`).
3. **Both repertoires are preserved.** The cause repertoire is preserved: its numerator follows from step 2, and its normalising sum follows from steps 1 and 2. The effect repertoire is preserved directly by step 2 (`causeRepIsoW`, `effectRepIsoW`).
4. **The intrinsic difference is preserved.** The supremum over states is the same once states are relabelled. The proof shows `≤` in both directions using `ciSup_le` and `idiff_ge` (`idiffIsoW`).
5. **Cuts are preserved.** The source set `M` is carried to `M.map e`, and:
   - membership in the source and target sets is preserved,
   - whether the complement is nonempty is preserved,
   - the set size is preserved,
   - the noising condition "agrees with x off M" is preserved.

   Together these give `cutMech q (M.map e) (e i) (x∘e⁻¹) = cutMech p M i x` (`cutMechIsoW`).
6. **Each cut loses the same amount.** Combining steps 3, 4 and 5, the loss for cut `M.map e` in the relabelled system equals the loss for cut `M` in the original (`phiMIsoW`).
7. **Φ is preserved.** `M ↦ M.map e` is a bijection between the admissible cuts of the two systems, with inverse `M' ↦ M'.map e⁻¹`. Because `n = m`, the condition `n = 1` is also preserved. So the two sets of cut losses are the same set, and the infima are equal. As a result, `CausalIso S T → bigPhi T = bigPhi S` (`bigPhiIsoW`).
8. **Apply the hypothesis twice.** From step 7, Φ(j) = Φ(i) > 0.
   - Applying the hypothesis to `j` gives that `j` is conscious and quantity(j) = Φ(j).
   - Applying it to `i` gives quantity(i) = Φ(i), so quantity(j) = quantity(i).
   - The quality clause of `i`, applied to the twin `j`, gives quality(j) = quality(i).

## Why the hypothesis is needed

The phenomenal facts in a world are free fields, so nothing in the physics forces them. Take the world `wNo`. Every system in it is the self-copying element, whose Φ is greater than 0, and no system has experience. System 0 is a causal twin of itself under the identity relabelling, yet it is not conscious. So `Result` fails there. Only the hypothesis ties having experience and its quantity to Φ, and step 7 then carries Φ across the twin relation.

```lean
open Classical

/-- Causal twins of a system with positive integrated information share
experience: the twin is conscious, with the same quantity and quality. -/
def Result (w : World) : Prop :=
  ∀ i j : ℕ, CausalIso (w.sys i) (w.sys j) → 0 < bigPhi (w.sys i) →
    w.conscious j ∧ w.quantity j = w.quantity i ∧ w.quality j = w.quality i
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim says the same thing as `Result`. A twin `j` (a relabelled copy of `i` in the matching state) of a system with Φ > 0 is conscious, and has the same quantity and quality as `i`. The "no zombie twins" wording adds nothing beyond that. A small caveat: "twin" here covers only relabelling of elements. It does not cover relabelling of state values (swapping what counts as ON and OFF), and the English never claims it does.
- **Doesn't rest on the wild part.** The only real work is step 7, showing that Φ stays the same when elements are relabelled. That is a symmetry property of the model's own definitions. The TPM product, the sums over states, the supremum and the infimum over cuts are all symmetric under reindexing along a bijection. It doesn't depend on the claim that consciousness is integrated information. The hypothesis is then just applied to `i` and to `j`:
  - The quality part of `Result` is already the hypothesis's third clause, restated word for word.
  - The consciousness and quantity parts come from "Φ(j) > 0, so j is conscious with quantity Φ(j)", plus Φ(j) = Φ(i) from the symmetry. So quantity(j) = quantity(i).
  
  The content is "Φ is invariant under relabelling elements, plus applying the hypothesis to both systems". That is a special case of what the hypothesis already says, joined to a lemma about the model's definitions. Nothing about consciousness is learned that the hypothesis didn't already state. The `wNo` argument only shows the hypothesis is used. It doesn't show the hypothesis is used in a non-trivial way.
- **Known.** IIT treats experience as identical to intrinsic cause–effect structure (IIT 4.0). Any well-defined Φ is invariant under relabelling elements, and the IIT literature takes that for granted. The real open question is invariance under relabelling *state values*. Hanson & Walker (2019) show that Φ can change from > 0 to 0 under a permutation of state labels ("isomorphic feed-forward zombies"). `CausalIso` here permutes elements only, so it avoids the case people actually dispute. A result that engaged that case could be interesting. This one confirms the easy direction.
- **Verdict:** don't keep it. It's a correct proof that a definition has a built-in symmetry, and it doesn't add physics.
- **Searches:** "integrated information theory Phi invariant under isomorphism relabelling causal structure same experience".

Sources:
- [Hanson & Walker, Integrated Information Theory and Isomorphic Feed-Forward Philosophical Zombies (arXiv:1908.09621)](https://arxiv.org/abs/1908.09621v2)
- [Entropy 21(11):1073 version](https://www.mdpi.com/1099-4300/21/11/1073/html)
- [Related preprint arXiv:2006.07390](https://pdf.arxiv.org/pdf/2006.07390)
- [IIT 4.0 (arXiv:2212.14787)](https://arxiv.org/pdf/2212.14787)
- [Wikipedia: Integrated information theory](https://en.wikipedia.org/wiki/Integrated_information_theory)
