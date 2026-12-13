# Fewer preon species force a reaction among quarks and leptons that every preon-number law allows

- Hypothesis: #69 Quarks and electrons are composite ([file](../../hypotheses/069-quarks-and-electrons-are-composite.md), [Lean](../../formal/H069.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [069-fewer-preon-species-force-a-reaction-among-quarks-and-lepton-try3.lean](069-fewer-preon-species-force-a-reaction-among-quarks-and-lepton-try3.lean)

## Result
Suppose every quark and lepton is composite and all twelve are built from fewer than twelve basic species. Then there is a nonzero set of integer multiplicities n_f, one for each of the 12 quarks and leptons, such that every basic species has net count zero:

Σ_f n_f · (number of species-b constituents of f) = 0 for every basic species b.

It follows that the electric charges also cancel: Σ_f n_f Q_f = 0.

Physically, put the fermions with n_f > 0 on one side and those with n_f < 0 on the other. This gives a nontrivial reaction among quarks and leptons that conserves the number of every preon species separately, and therefore also conserves charge. So preon-number conservation laws cannot forbid every conversion of quarks and leptons into one another. In particular, they cannot give all twelve quark and lepton numbers separately, as the Standard Model with elementary fermions does. Any protection against processes like proton decay or flavour change has to come from dynamics, not from counting constituents.

## How it follows from the hypothesis
1. Let S be the set of basic species actually used. For each fermion f, form its preon-count vector v_f ∈ ℤ^S, where v_f(b) is the multiplicity of b in f.
2. ℤ^S is a free ℤ-module of rank |S|. The hypothesis says |S| < 12, the number of fermions. A linearly independent family has at most rank-many members, so the 12 vectors v_f are not ℤ-linearly independent.
3. So there are integers n_f, not all zero, with Σ n_f v_f = 0. Evaluating this at each used species b gives the count balance for b.
4. A species that is not used appears in no fermion. Its count is zero for every f, so its balance holds trivially.
5. Charge additivity gives Q_f = Σ_b count_b(f) · q_b. A lemma proved by multiset induction rewrites the sum over the multiset as a sum over all species. Swapping the order of summation gives Σ_f n_f Q_f = Σ_b q_b · (Σ_f n_f count_b(f)). Every bracket is zero by steps 3 and 4.

## Why the hypothesis is needed
In the Standard-Model-like `elementaryWorld`, each fermion is a single basic field, and different fermions use different fields. The count balance for the species e(f) then reads n_f = 0, so every n_f vanishes. No nontrivial relation exists, and `Result` fails. The proof uses the preon claim "fewer basic species than quark and lepton species" in an essential way, in the rank bound of step 2.

```lean
/-- There is a nontrivial integer combination of quarks and leptons in which the net
number of every basic species vanishes (a reaction conserving every preon number), and
which therefore also conserves electric charge. -/
def Result (w : World) : Prop :=
  ∃ n : Fermion → ℤ, n ≠ 0 ∧
    (∀ b : Fin w.nBasic, ∑ f, n f * ((w.content f).count b : ℤ) = 0) ∧
    ∑ f, (n f : ℚ) * smCharge f.2 = 0
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The core English statement does match `Result`: there is a nonzero integer vector n where every basic species has net count zero, and electric charge also cancels. The English then goes further than `Result` in two places:
  - "Any protection against processes like proton decay or flavour change has to come from dynamics, not from counting constituents." `Result` only says that additive preon-species counts can't forbid every reaction. It says nothing about other protections, such as discrete symmetries, gauge or chiral selection rules, or generation quantum numbers that aren't species counts.
  - Calling the reaction "nontrivial" is misleading. In the witness `rishonWorld`, every generation has the same content, so n = e_(g1,u) − e_(g2,u) satisfies `Result`. That "reaction" is just a relabelling of generations, with no constituent rearrangement.

  I'm treating this extra interpretation as overclaiming, so the answer is NO.
- **FROM_WILD.** `Result` follows from linear algebra alone: 12 vectors in ℤ^S with |S| < 12 must be linearly dependent. Charge cancellation then follows from the modelling assumption `charge_add`. The physical content of the hypothesis is never used:
  - The compositeness clause (every fermion has at least 2 constituents) plays no part in the proof.
  - Only the cardinality bound "fewer used species than 12" is needed. That bound is a counting condition, and the formalizer packaged it into the hypothesis.
  - Any world using fewer than 12 species gives the result, whether or not the fermions are composite in any physical sense. In this model a world can't use fewer than 12 species with every fermion a single field, because then fermions would share a field and so share a charge, which contradicts `charge_add` for different charges. Still, the result is a dimension count and the "wild" part only supplies the number.

  The hypothesis is used decoratively, so the answer is NO.
- **NOVELTY.** This is textbook-level knowledge about preon models. Harari's rishon model conserves only the rishon numbers, which gives exact B−L with B and L not conserved separately. It explicitly allows u + u → d + e⁺ (proton decay), and Harari–Seiberg write Q = F/6 + (B−L)/2. That a few preon numbers can't reproduce 12 separate fermion numbers was understood from the start, and the rank argument behind it is trivial.
- **Searches:** "rishon model conserved quantum numbers baryon lepton number preon number conservation B-L".
- **Sources:**
  - [Rishon model (Wikipedia)](https://en.wikipedia.org/wiki/Rishon_model)
  - [Harari, "A schematic model of quarks and leptons"](https://www.weizmann.ac.il/particle/harari/sites/particle.harari/files/uploads/schematic_model_of_quarks_and_leptons.pdf)
  - [hep-ph/9909569 (preon review)](https://arxiv.org/pdf/hep-ph/9909569)
  - [arXiv:2605.28608](https://arxiv.org/pdf/2605.28608)
- **Verdict:** Not worth keeping.
