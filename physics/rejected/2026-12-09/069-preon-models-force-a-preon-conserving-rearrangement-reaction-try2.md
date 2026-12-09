# Preon models force a preon-conserving rearrangement reaction among quarks and leptons

- Hypothesis: #69 Quarks and electrons are composite ([file](../../hypotheses/069-quarks-and-electrons-are-composite.md), [Lean](../../formal/H069.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [069-preon-models-force-a-preon-conserving-rearrangement-reaction-try2.lean](069-preon-models-force-a-preon-conserving-rearrangement-reaction-try2.lean)

## Result

Assume the preon hypothesis holds. Then some nonzero integer combination of the 12 observed quarks and leptons has zero net preon number for every basic species. In other words, there is an integer vector c, not all zero, such that for every basic species b:

Σ_f c_f · (number of copies of b inside f) = 0.

Put the fermions with c_f > 0 into an initial state, each one repeated c_f times. Put those with c_f < 0 into a final state. The two states then hold exactly the same constituents. So rearranging the constituents turns one collection of observed fermions into a different one. This gives a nontrivial linear reaction relation among quarks and leptons.

## How it follows from the hypothesis

1. Let S be the set of basic species actually used. For each fermion f, form its preon-count vector v_f in ℤ^S, where v_f(b) is the number of copies of b inside f.
2. ℤ^S is a free ℤ-module of rank |S|. If the twelve vectors were linearly independent, then 12 ≤ |S|.
3. The hypothesis says |S| < 12. So the twelve vectors v_f are linearly dependent over ℤ: there are integers c_f, not all zero, with Σ c_f v_f = 0.
4. For a species b in S, the b-coordinate of this identity says the net preon number of b is zero.
5. A species b outside S occurs in no fermion. Every count for b is 0, so its net preon number is also 0.

## Why the hypothesis is needed

The Result fails in the Standard-Model-like world `elementaryWorld`. There, each fermion f is its own single basic field e(f), and e is injective. In any relation, the net count of species e(f) is exactly c_f, so every coefficient must be zero and no reaction relation exists. The relation comes from the core preon claim that there are fewer basic species than observed fermions.

```lean
/-- Net number of preons of species `b` carried by an integer combination `c` of the
observed quarks and leptons (positive entries: initial state, negative: final state). -/
def netPreon (w : World) (c : Fermion → ℤ) (b : Fin w.nBasic) : ℤ :=
  ∑ f, c f * ((w.content f).count b : ℤ)

/-- There is a nontrivial integer reaction among quarks and leptons that conserves the
number of every basic constituent species (a pure preon-rearrangement process). -/
def Result (w : World) : Prop :=
  ∃ c : Fermion → ℤ, c ≠ 0 ∧ ∀ b : Fin w.nBasic, netPreon w c b = 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English matches `Result`. `Result` says there is a nonzero integer vector c over the 12 fermions with net count Σ c_f·count_b(f) = 0 for every basic species b. The "initial state / final state" reading is a fair interpretation of that. It also adds nothing physical: no charge, spin or dynamics. One complaint about the wording: calling it a "reaction" is generous. Nothing in the model says the process can happen. It is only a bookkeeping identity on constituent counts.
- **FROM_WILD:** NO. The result is just a rank count. Twelve vectors in ℤ^S with |S| < 12 must be linearly dependent over ℚ, and clearing denominators gives integer coefficients. That is standard linear algebra.
  - The compositeness part of the hypothesis is never used. That conjunct is "every fermion has at least 2 constituents" (`2 ≤ card`), which the proof does not touch. Only the clause "fewer species than fermions" matters.
  - So the result also holds in worlds that are not composite at all. Take a world with 12 single-field pointlike fermions where two of them share one basic field, for example with equal charge. Then |S| < 12 and `Result` holds trivially.
  - The "fewer species" clause is close to a restatement of `Result`. Fewer generators than objects is essentially the statement that the objects' content vectors are dependent.
  - In the witness `rishonWorld` the relation is degenerate. Every generation has the same content, so u₁ − u₂ = 0 already works. That is a "reaction" that turns a fermion into its own copy in another generation, which is not a physical prediction.
  - The "why the hypothesis is needed" argument only shows that the counting clause is needed. It does not show that the speculative physics claim is needed.
- **NOVELTY:** KNOWN. That preon models allow constituent-rearrangement processes is old and standard. In Harari's rishon model, rishon-number conservation lets B and L change separately while B − L is conserved. These are exactly such rearrangements, e.g. proton-decay-type processes. Generalised preon-number bookkeeping (Q = F/6 + (B−L)/2) also appears in the literature. Search used: "rishon model preon number conservation rearrangement processes quarks leptons".
  - [Rishon model (Wikipedia)](https://en.wikipedia.org/wiki/Rishon_model)
  - [Harari, "A schematic model of quarks and leptons"](https://www.weizmann.ac.il/particle/harari/sites/particle.harari/files/uploads/schematic_model_of_quarks_and_leptons.pdf)
  - [arXiv hep-ph/9909569](https://arxiv.org/pdf/hep-ph/9909569)
  - [arXiv 1503.07773](https://arxiv.org/pdf/1503.07773)
- **Verdict:** not worth keeping. It is a trivial pigeonhole/rank result driven by a counting clause, not by compositeness, and the physics content is long known.
