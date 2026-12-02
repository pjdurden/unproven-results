# Every charged composite quark or lepton has a constituent with at most half its charge

- Hypothesis: #69 Quarks and electrons are composite ([file](../../hypotheses/069-quarks-and-electrons-are-composite.md), [Lean](../../formal/H069.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [069-every-charged-composite-quark-or-lepton-has-a-constituent-wi-try2.lean](069-every-charged-composite-quark-or-lepton-has-a-constituent-wi-try2.lean)

## Result
If the preon hypothesis holds, every electrically charged quark and lepton contains at least one basic constituent whose charge, divided by the fermion's own charge, is at most 1/2. Concretely:
- every up-type quark contains a constituent of charge at most +1/3;
- every down-type quark contains a constituent of charge at least -1/6;
- every charged lepton contains a constituent of charge at least -1/2.

So no charged quark or lepton can be built only from pieces that each carry more than half of its charge in the same direction. For example, an electron cannot be made only of pieces of charge -1, and an up quark cannot be made only of pieces of charge 2/3. In the Standard Model picture, each fermion is its own single field and carries its whole charge, a ratio of 1. So the Result fails there.

## How it follows from the hypothesis
1. Fix a fermion f with charge q ≠ 0. Give each constituent b the ratio r_b = (charge of b) · q⁻¹.
2. Charge adds over constituents, so the ratios add up to q · q⁻¹ = 1 (lemma `sum_map_mul_const`).
3. Suppose, for contradiction, that every constituent has r_b > 1/2.
4. The content of f is not empty. If every element of a nonempty multiset is greater than a, then (number of elements) · a < sum (lemma `card_mul_lt_sum`, proved by induction). Applying this gives card(content f) · 1/2 < 1.
5. The preon hypothesis makes f a bound state, so card(content f) ≥ 2. Then card · 1/2 ≥ 1, which contradicts step 4. So some constituent has r_b ≤ 1/2.

## Why the hypothesis is needed
The modelling assumptions allow an elementary fermion: a single basic field that carries its own charge. Its only constituent has ratio exactly 1. In `elementaryWorld`, the first-generation up quark has radius 0, so it has exactly one constituent a. Charge additivity then forces charge(a) = 2/3, and (2/3)/(2/3) = 1 > 1/2, so the Result fails. The proof needs the "bound state of at least two constituents" part of the hypothesis together with charge additivity. Without compositeness the bound cannot be derived.

```lean
/-- Every electrically charged quark and lepton contains a basic constituent carrying at
most half of its charge (measured along the direction of its own charge). -/
def Result (w : World) : Prop :=
  ∀ f : Fermion, smCharge f.2 ≠ 0 →
    ∃ b ∈ w.content f, w.basicCharge b / smCharge f.2 ≤ 1 / 2
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **Match.** The English matches the Lean. If ratio ≤ 1/2, the bounds are: up quark constituent charge ≤ +1/3, down quark ≥ −1/6, charged lepton ≥ −1/2. All three agree with `basicCharge b / smCharge ≤ 1/2`, and the English claims nothing beyond that.

**From the wild part.** It doesn't come from it. The Result is an averaging (pigeonhole) fact: if n ≥ 2 real numbers add up to q ≠ 0, then at least one of them, divided by q, is ≤ 1/n ≤ 1/2. The proof uses only two things:
- the cardinality clause `2 ≤ card (content f)`, which just says "more than one piece";
- `charge_add`, which is a modelling assumption.

The real content of the preon idea is the "fewer, more basic species" clause, `constituentsUsed.card < 12`, and the proof never uses it. It also says nothing about generations being excitations, or about the compositeness scale or radius. So the hypothesis enters only as "has ≥ 2 parts", and the conclusion is standard arithmetic about any additive quantity split into parts. It isn't a physical consequence of preons.

The bound is also very weak:
- Constituents can carry zero or opposite-sign charge, so a neutral V rishon or one big negative piece satisfies it trivially.
- It says nothing about which charges are actually allowed, such as the 1/3 quantisation.
- It says nothing physical beyond "not all pieces can carry more than their share".

The contrast with `elementaryWorld` is only the card = 1 case, the definition of elementary, so it doesn't show any real dependence on the wild hypothesis.

**Novelty.** It's known, or at least trivial. Fractional preon charges are textbook: the Harari–Shupe rishons have charges T = +1/3 and V = 0, and every quark and lepton is a three-rishon triplet. Those concrete models already go well past "some constituent has ≤ half the charge", and the general statement is basic arithmetic that the literature doesn't bother to state. A search ("preon constituents fractional charge rishon model") turned up only the standard rishon and preon results.

**Verdict:** not worth keeping.

Sources:
- [Rishon model (Wikipedia)](https://EN.wikipedia.com/wiki/Rishon_model)
- [Harari, "A schematic model of quarks and leptons"](https://www.weizmann.ac.il/particle/harari/sites/particle.harari/files/uploads/schematic_model_of_quarks_and_leptons.pdf)
- [The Harari–Shupe preon model and nonrelativistic quantum phase space, arXiv:0803.0223](https://arxiv.org/pdf/0803.0223)
- [arXiv:hep-ph/9904493](https://arxiv.org/pdf/hep-ph/9904493)
