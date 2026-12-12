# In a preon world, every quark and lepton contains a constituent that carries at most half of its electric charge

- Hypothesis: #69 Quarks and electrons are composite ([file](../../hypotheses/069-quarks-and-electrons-are-composite.md), [Lean](../../formal/H069.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [069-in-a-preon-world-every-quark-and-lepton-contains-a-constitue-try2.lean](069-in-a-preon-world-every-quark-and-lepton-contains-a-constitue-try2.lean)

## Result
Suppose every quark and lepton is a bound state of preons. Then each one contains a constituent whose charge, projected onto the fermion's own charge Q, is at most half of Q. In symbols: some constituent b has q_b·Q ≤ Q²/2. Concretely:
- every up-type quark contains a constituent with charge ≤ 1/3;
- every down-type quark contains a constituent with charge ≥ −1/6;
- every charged lepton contains a constituent with charge ≥ −1/2.

This means a composite fermion's charge cannot sit entirely in constituents that each carry most of it. Either the charge is split into smaller pieces, or some constituent has charge of the opposite sign. The Standard Model picture breaks this rule: the up quark's only "constituent" is the up quark itself, and it carries the full charge 2/3.

## How it follows from the hypothesis
1. Lemma `sum_mul_gt` (strict averaging, proved by induction on a multiset): take any nonempty multiset of charges in which every element x has x·Q > Q²/2. Then (number of elements)·(Q²/2) < (sum)·Q.
2. Pick a fermion f with charge Q and assume the Result fails for it. Then every constituent charge x has x·Q > Q²/2. The lemma applies to the multiset of constituent charges, because `content_ne` says that multiset is nonempty.
3. Charge additivity (`charge_add`) says those charges sum to Q. Step 1 then gives card·(Q²/2) < Q².
4. The preon hypothesis gives card ≥ 2, and Q²/2 ≥ 0, so card·(Q²/2) ≥ Q². Combined with step 3 this gives Q² < Q², which is a contradiction.

## Why the hypothesis is needed
The bound comes from the bound-state clause. With k ≥ 2 constituents, the average projected constituent charge is Q²/k ≤ Q²/2. With only one constituent the average is Q², and nothing forces any constituent below that. In `elementaryWorld`, each fermion is its own pointlike field. The up quark's only constituent has charge 2/3, and (2/3)·(2/3) = 4/9 > 2/9 = (2/3)²/2, so the Result fails there. That is `needs`.

```lean
/-- Every quark and lepton contains a constituent carrying at most half of its electric
charge, measured along the direction of that charge: `q_b * Q ≤ Q^2 / 2`. -/
def Result (w : World) : Prop :=
  ∀ f : Fermion, ∃ b ∈ w.content f,
    w.basicCharge b * smCharge f.2 ≤ (smCharge f.2) ^ 2 / 2
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English body states the Lean `Result` correctly, including the "projected onto Q" form q_b·Q ≤ Q²/2. The worked cases check out:
  - up quark: q_b·(2/3) ≤ 2/9 gives q_b ≤ 1/3
  - down quark: q_b·(−1/3) ≤ 1/18 gives q_b ≥ −1/6
  - charged lepton: q_b·(−1) ≤ 1/2 gives q_b ≥ −1/2
  
  Two small problems. The headline "at most half of its electric charge" is looser than the formula, though the body fixes that. For neutrinos (Q = 0) the statement is empty, and the English never says so. Neither makes the claim stronger than the Lean, so I mark YES.
- **From the wild part.** The Result is just the averaging (pigeonhole) principle. If k ≥ 2 real numbers sum to Q, the smallest of the values x·Q is at most Q²/k ≤ Q²/2. It uses only two things:
  - the clause "card ≥ 2", which simply defines "bound state";
  - the modelling assumption `charge_add`.
  
  The interesting half of the hypothesis is never used. That half says the basic species are fewer than the 12 quark and lepton species. The pointlike/radius assumptions, the masses and the generation structure are not used either. The bound holds for any composite object whose charge adds up. The proton (uud, where d = −1/3 satisfies the bound) shows it is not about preons at all. Nothing here constrains preon models or touches experiment, such as the contact-scale limits of 7 TeV or more. Real models also satisfy it trivially: the rishon model uses charges of +1/3 and 0, and other schemes use ±1/6. Not worth keeping.
- **Novelty.** I ran one web search on preon and rishon constituent charges. Charge additivity over preons is standard, and the min ≤ average fact is elementary mathematics. Nobody would publish this as a result because it is a trivial consequence of the setup. I found no separate statement of it, and none is needed to call it known.
- **Sources:**
  - [Preon (Wikipedia)](https://EN.wikipedia.com/wiki/Preon)
  - [Harari–Shupe preon model, arXiv:0803.0223](https://arxiv.org/pdf/0803.0223)
  - [arXiv:hep-ph/9904493](https://arxiv.org/pdf/hep-ph/9904493)
  - [Harari–Shupe observation without preons, arXiv:1503.07773](https://arxiv.org/pdf/1503.07773)
