# Fewer preons than quark and lepton species force a constituent-conserving rearrangement between two different sets of quarks and leptons

- Hypothesis: #69 Quarks and electrons are composite ([file](../../hypotheses/069-quarks-and-electrons-are-composite.md), [Lean](../../formal/H069.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [069-fewer-preons-than-quark-and-lepton-species-force-a-constitue-try2.lean](069-fewer-preons-than-quark-and-lepton-species-force-a-constitue-try2.lean)

## Result
If the preon hypothesis holds, there are two different finite collections of observed quarks and leptons that contain exactly the same constituents. "Different" means at least one fermion appears a different number of times in the two collections. "Same constituents" means every basic species appears the same total number of times in both. So one collection can turn into the other just by rearranging the same preons, with no preon created or destroyed. This means no conserved preon number can forbid the transition. In the Standard Model picture, where each fermion is its own basic field, no such pair of collections exists.

## How it follows from the hypothesis
1. Let S be the set of basic species actually used. Give each fermion f an integer vector of preon numbers, v_f ∈ ℤ^S, where v_f(b) is how many times species b occurs in f.
2. The second clause of the hypothesis says |S| < 12, the number of quark and lepton species. So we have 12 vectors in the free ℤ-module ℤ^S, which has rank |S| < 12.
3. In a free ℤ-module of rank r, a linearly independent family has at most r members (Mathlib: `LinearIndependent.fintype_card_le_finrank`). So the 12 vectors are linearly dependent: there is an integer vector g, not all zero, with Σ_f g_f v_f = 0.
4. Split g into its positive part n_f = max(g_f, 0) and its negative part m_f = max(−g_f, 0). Since g_f = n_f − m_f, the relation becomes Σ n_f v_f(b) = Σ m_f v_f(b) for every used species b.
5. A species b that is not used occurs in no fermion, so both sides are 0 for it too.
6. For some fermion i, g_i ≠ 0. Exactly one of n_i and m_i is positive there, so n ≠ m.

## Why the hypothesis is needed
In `elementaryWorld` each fermion is a single basic field, and different fermions are different fields. In a collection n, the count of the field for fermion f is just n_f. So having the same constituents forces n = m, and Result fails. Physically, preon-number conservation forbids every rearrangement exactly when the constituent vectors are independent. That cannot happen once there are fewer basic species than quark and lepton species.

```lean
/-- Two different collections of quarks and leptons (given by multiplicities `n` and `m`)
contain exactly the same number of every basic constituent species, so one can turn into
the other by moving preons around. -/
def Result (w : World) : Prop :=
  ∃ n m : Fermion → ℕ, n ≠ m ∧
    ∀ b : Fin w.nBasic,
      ∑ f, n f * (w.content f).count b = ∑ f, m f * (w.content f).count b
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** `Result w` only says that two different multiplicity vectors n ≠ m give the same constituent counts. The English claims more:
  - It says one collection "can turn into the other just by rearranging the same preons" and that "no conserved preon number can forbid the transition." Those are claims about dynamics. Result says nothing about dynamics or about the other quantum numbers and selection rules a real preon model would have.
  - It also says the pair doesn't exist in the Standard Model. That is a separate statement about `elementaryWorld`, not part of `Result w`.
- **FROM_WILD.** The wild part of the hypothesis is compositeness: every fermion is made of at least 2 constituents. The proof never uses that clause. It uses only the counting clause, |used species| < 12. From there it is standard linear algebra: 12 integer vectors in a space of rank under 12 must be linearly dependent, and splitting the dependence into its positive and negative parts gives n and m. That is a pigeonhole fact about vectors, not physics.
  - You don't need compositeness for this. Any 12 particles built from fewer than 12 species give the same result, even if some fermions are single fields. Any world where two fermions share the same content also gives it.
  - In the witness world, every generation has the same content. So the pair is just n = one e⁻ from generation 1 and m = one e⁻ from generation 2. The "result" there is a property the model was built to have.
  - The English line "preon-number conservation forbids every rearrangement exactly when the constituent vectors are independent" is the textbook statement that a linear map has a nonzero kernel when it goes into a smaller space. Nothing about it depends on preons.
- **NOVELTY.** It is well known that preon models with few constituents relate particle collections and don't conserve the usual quantum numbers. In the rishon model, B and L are not separately conserved, only B−L via rishon count. Higher generations are built from the same constituents (as excitations, or with extra rishon–antirishon pairs), and inter-generation transitions are discussed as suppressed, not forbidden. The linear-algebra core is elementary.
  - Search: "rishon model generations same constituent content preon number conservation transitions between generations".
- **Verdict:** not worth keeping. It's a dimension count dressed in preon language.

Sources:
- [Rishon model (Wikipedia)](https://en.wikipedia.org/wiki/Rishon_model)
- [Harari, "A schematic model of quarks and leptons"](https://www.weizmann.ac.il/particle/harari/sites/particle.harari/files/uploads/schematic_model_of_quarks_and_leptons.pdf)
- [arXiv hep-ph/9904493](https://arxiv.org/pdf/hep-ph/9904493)
- [arXiv 1609.04034 (generation model)](https://arxiv.org/pdf/1609.04034)
- [arXiv 2605.28608](https://arxiv.org/pdf/2605.28608)
