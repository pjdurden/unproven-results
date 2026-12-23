# In a preon world, every quark and lepton contains a constituent carrying at most half of its electric charge

- Hypothesis: #69 Quarks and electrons are composite ([file](../../hypotheses/069-quarks-and-electrons-are-composite.md), [Lean](../../formal/H069.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [069-in-a-preon-world-every-quark-and-lepton-contains-a-constitue-try2.lean](069-in-a-preon-world-every-quark-and-lepton-contains-a-constitue-try2.lean)

## Result
Assume every quark and lepton is a bound state of preons, and that electric charge adds up over the constituents. Then every observed fermion f with charge Q contains a basic constituent b whose charge q_b satisfies

  2 · q_b · Q ≤ Q².

So b carries at most half of f's charge, measured along the direction of that charge. In particular:
- every up-type quark (Q = 2/3) contains a constituent of charge at most 1/3;
- every down-type quark (Q = -1/3) contains a constituent of charge at least -1/6;
- every charged lepton (Q = -1) contains a constituent of charge at least -1/2.

No charged quark or lepton can be built only from constituents that each carry its full charge or more. Each one must contain a piece that is neutral, of opposite sign, or carries only a fraction of its charge. The elementary (Standard Model) picture breaks this: the up quark's only constituent is itself, and its charge is 2/3 > 1/3.

## How it follows from the hypothesis
1. Counting lemma (`card_mul_lt_sum`): take a nonempty multiset in which every element's value is strictly greater than a. Then the sum of the values is strictly greater than (number of elements) · a. Proof: split off one element, s = x :: t. That element gives a strict inequality. The rest give card t · a ≤ Σ over t. The identity Σ_t a = card t · a (`sum_const_map_eq`) is proved by induction.
2. Fix f with charge Q. Suppose, for contradiction, that every constituent b has Q² < 2 q_b Q.
3. Apply step 1 with a = Q² and value q_b · 2Q. This gives card(content f) · Q² < Σ_b q_b · 2Q.
4. Charge additivity turns the right-hand side into (Σ_b q_b) · 2Q = Q · 2Q = 2Q².
5. The compositeness part of the hypothesis gives card(content f) ≥ 2. Since Q² ≥ 0, this means card · Q² ≥ 2Q², which contradicts step 3.

## Why the hypothesis is needed
In `elementaryWorld` every fermion is its own single basic field. The up quark's only constituent has charge 2/3, and 2 · (2/3)(2/3) = 8/9 > 4/9, so the Result fails. The argument depends on there being at least two constituents. With only one constituent, "at most half" becomes "all of it", and the inequality fails for every charged fermion.

```lean
/-- Charge fractionation: every quark/lepton contains a basic constituent carrying at most
half of its electric charge (projected onto the direction of that charge). -/
def Result (w : World) : Prop :=
  ∀ f : Fermion, ∃ b ∈ w.content f,
    2 * (w.basicCharge b * smCharge f.2) ≤ smCharge f.2 * smCharge f.2
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: I'd drop this one. It is the averaging argument (pigeonhole) wearing physics clothes.

- **Match.** The English claim says what `Result` says. It reads 2·q_b·Q ≤ Q² correctly as "at most half of the charge, measured along the charge's direction". The worked examples are right: q ≤ 1/3 for the up-type quark, q ≥ −1/6 for the down-type quark, q ≥ −1/2 for the charged lepton. The phrases "neutral, of opposite sign, or a fraction" are a looser but fair paraphrase. One thing to note: for neutrinos (Q = 0) the statement is empty, because 0 ≤ 0 always holds.

- **From the wild part.** If n numbers sum to Q, then one of them satisfies q_b·Q ≤ Q²/n. With n ≥ 2 that gives ≤ Q²/2. That is all the result is. The proof uses only two inputs:
  - charge adds up over constituents, which is a modelling assumption in `World`;
  - each fermion has at least 2 constituents.

  The second part of the hypothesis, "fewer basic species than quark/lepton species", is never used. That part is the real preon content, since the three generations are supposed to come from a small shared set of constituents. The "≥2 constituents" condition is used only as the number n in the averaging bound. So the hypothesis enters trivially. Any object that splits additively into two or more parts has this property: a sum of two or more numbers always has a part no bigger than half. Nothing about compositeness dynamics, scales, generations or the "fewer species" claim is tested. The contrast with the elementary world shows nothing either: it just says that a sum of one number is that number.

- **Novelty.** The maths is the elementary averaging argument. On the physics side, preon models have assigned fractional constituent charges since the 1970s–80s. Examples are the Harari–Shupe rishons, where T has charge 1/3 and V has charge 0, and the "preon trinity" model with charges +1/3, −2/3, +1/3. Constituents carrying part of the charge are built into how those models are made. My search found no paper stating this bound by itself, which is expected for something this obvious, so I'm treating it as known. Search: "preon constituent charge fraction composite quark lepton charge additivity…". Sources:
  - [Wikipedia: Preon](https://en.wikipedia.org/wiki/Preon)
  - [Preon Trinity, hep-ph/0208135](https://arxiv.org/pdf/hep-ph/0208135)
  - [Composite Leptons and Quarks from Hexad Preons, arXiv:1112.0181](https://arxiv.org/pdf/1112.0181)
  - [Leptoquarks in a self-consistent preon model, arXiv:2604.27016](https://arxiv.org/pdf/2604.27016)
