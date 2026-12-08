# Every composite quark or lepton has a constituent carrying at most half of its electric charge

- Hypothesis: #69 Quarks and electrons are composite ([file](../../hypotheses/069-quarks-and-electrons-are-composite.md), [Lean](../../formal/H069.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [069-every-composite-quark-or-lepton-has-a-constituent-carrying-a-try2.lean](069-every-composite-quark-or-lepton-has-a-constituent-carrying-a-try2.lean)

## Result
Take any world where every quark and lepton is a bound state, made of at least two constituents. Write Q for the fermion's charge. Then each quark and lepton contains at least one basic constituent whose charge q satisfies 2·Q·q ≤ Q². In words, some constituent carries at most half of the fermion's charge in the direction of that charge, or carries charge of the opposite sign. Applied to each fermion type:
* **Electron:** it must contain a constituent with charge q ≥ -1/2. So no constituent can carry charge -1 or anything more negative than -1/2 unless some other constituent compensates.
* **Up quark:** it must contain a constituent with charge q ≤ 1/3.
* **Down quark:** it must contain a constituent with charge q ≥ -1/6. This is a stricter limit than the quark's own -1/3.

In a world where the electron is its own single basic field, its only constituent has charge -1, and the result fails.

## How it follows from the hypothesis
1. Fix a fermion f with charge Q, and suppose, to get a contradiction, that every constituent b satisfies Q² < 2·Q·q(b).
2. The content of f is nonempty (`content_ne`), so pick a constituent b₀ and write the content as b₀ added to a remaining multiset t.
3. The hypothesis says f has at least 2 constituents, so t has at least 1 element.
4. Charge additivity gives q(b₀) + Σ_t q = Q. Multiply by Q: Q·q(b₀) + Q·Σ_t q = Q².
5. Every element of t satisfies Q²/2 ≤ Q·q(b). Summing over t (helper lemma `card_mul_le_sum`, proved by multiset induction) and pulling Q out of the sum (`sum_map_mul`) gives |t|·Q²/2 ≤ Q·Σ_t q.
6. Since |t| ≥ 1 and Q² ≥ 0, we get Q·Σ_t q ≥ Q²/2. Together with Q·q(b₀) > Q²/2, this gives Q·q(b₀) + Q·Σ_t q > Q². That contradicts step 4.

## Why the hypothesis is needed
In the Standard-Model-like `elementaryWorld`, the electron consists of one basic field of charge -1. Then 2·(-1)·(-1) = 2 > 1 = (-1)², so no constituent meets the bound and Result fails. The argument depends on the "at least two constituents" part of the hypothesis together with charge additivity: the total charge has to be split among several pieces, so they cannot all carry the full amount. With only one constituent, the charge does not have to be split at all.

```lean
/-- Every quark and lepton contains a basic constituent carrying at most half of its
electric charge in the direction of that charge (or charge of opposite sign):
`2 * Q * q ≤ Q ^ 2`. -/
def Result (w : World) : Prop :=
  ∀ f : Fermion, ∃ b ∈ w.content f,
    2 * (smCharge f.2 * w.basicCharge b) ≤ smCharge f.2 ^ 2
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The headline and the formula 2·Q·q ≤ Q² match `Result`. The three per-fermion bounds are correct: electron q ≥ −1/2, up quark q ≤ 1/3, down quark q ≥ −1/6. The neutrino case (Q = 0) is trivially true and isn't mentioned. The trouble is the electron bullet. "No constituent can carry charge −1 or anything more negative than −1/2 unless some other constituent compensates" reads like a limit on every constituent. `Result` is only an existence claim: one constituent with q ≥ −1/2 is enough. Something like {−2, +1} still satisfies it. The English opening also says "any world where every quark and lepton is a bound state" (all of `Hypothesis`), but only the first conjunct is used. Since I'm not sure the wording matches, I'm answering NO.
- **FROM_WILD.** This is an averaging (pigeonhole) fact. If n ≥ 2 numbers add up to Q, then at least one has Q·qᵢ ≤ Q²/n ≤ Q²/2. Only two things are used: the modelling assumption that charge adds up, and "at least 2 constituents", which is just the definition of composite. The physics content of the preon idea plays no part. Neither does the "fewer basic species" conjunct, which is the only part that captures "fewer, more basic particles". The failure in `elementaryWorld` only shows that a sum with one term isn't split, which says nothing. The result is decorative and follows from elementary arithmetic.
- **NOVELTY.** Constituents carrying fractions of the fermion's charge are the textbook starting point of preon models. In Harari–Shupe rishons, T = +1/3 and V = 0, and three constituents give the quark and lepton charges. The "some piece carries at most half" bound is a trivial consequence and is implicit in every such model. Searched "preon model constituent charges fractional sum rishon".
- **Verdict.** Not worth keeping.

Sources:
- [Rishon model (Wikipedia)](https://en.wikipedia.org/wiki/Rishon_model)
- [Preon (Wikipedia)](https://EN.wikipedia.com/wiki/Preon)
- [arXiv 0803.0223 – Harari–Shupe preon model and nonrelativistic quantum phase space](https://arxiv.org/pdf/0803.0223)
- [arXiv 1503.07773 – The Harari–Shupe observation without preons](https://arxiv.org/pdf/1503.07773)
- [arXiv hep-ph/0503213 – A topological model of composite preons](https://arxiv.org/pdf/hep-ph/0503213)
- [arXiv hep-ph/9904493](https://arxiv.org/pdf/hep-ph/9904493)
