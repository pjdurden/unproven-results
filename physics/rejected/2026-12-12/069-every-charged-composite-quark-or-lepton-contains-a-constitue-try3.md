# Every charged composite quark or lepton contains a constituent carrying at most half its charge

- Hypothesis: #69 Quarks and electrons are composite ([file](../../hypotheses/069-quarks-and-electrons-are-composite.md), [Lean](../../formal/H069.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [069-every-charged-composite-quark-or-lepton-contains-a-constitue-try3.lean](069-every-charged-composite-quark-or-lepton-contains-a-constitue-try3.lean)

## Result
In any world where the preon hypothesis holds, take any electrically charged quark or lepton with charge Q. At least one of its basic constituents has charge q that satisfies 2·q·Q ≤ Q². Put another way, q/Q ≤ 1/2: that constituent carries at most half of the particle's charge in the same direction, or no charge, or charge of the opposite sign.

Applied to the observed charges, in every generation:
- the electron contains a constituent with charge ≥ -1/2,
- the up-type quark contains one with charge ≤ 1/3,
- the down-type quark contains one with charge ≥ -1/6.

So no charged quark or lepton can be built only from constituents that each carry its full charge or more. Some fraction of the charge is always spread out or cancelled inside the particle.

## How it follows from the hypothesis
1. Fix a fermion f with charge Q ≠ 0. Its constituent multiset s has charges that add up to Q (`charge_add`). The hypothesis gives card s ≥ 2.
2. Suppose the result is false: every constituent b has Q² < 2·Q·q_b.
3. Since s is nonempty, write s = x :: t. Because card s ≥ 2, card t ≥ 1.
4. Add the assumed inequality over t (an induction on multisets): card(t)·Q² ≤ Σ_t 2Q·q_b = 2Q·Σ_t q_b.
5. Add the strict inequality for x: (card t + 1)·Q² < 2Q·(q_x + Σ_t q_b) = 2Q·Q = 2Q².
6. Since card t ≥ 1 and Q² > 0, the left side is at least 2Q². That is a contradiction.

The underlying idea is an averaging argument. Over n ≥ 2 constituents the average of q_b/Q is 1/n ≤ 1/2, so some constituent is at or below 1/2.

## Why the hypothesis is needed
In the Standard-Model-like `elementaryWorld`, the electron is its own single basic field with charge -1. Its only constituent then gives 2·(-1)(-1) = 2, which is more than (-1)² = 1, so the Result fails. The argument uses compositeness directly: with one constituent, the average of q/Q is 1, not at most 1/2. The proof uses the "at least two constituents" half of the hypothesis together with charge additivity. It does not use pigeonhole.

```lean
/-- Every electrically charged quark or lepton (charge Q ≠ 0) has a basic constituent of
charge q with 2·q·Q ≤ Q², i.e. q/Q ≤ 1/2: some constituent carries at most half the
particle's charge in its direction. -/
def Result (w : World) : Prop :=
  ∀ f : Fermion, smCharge f.2 ≠ 0 →
    ∃ b ∈ w.content f, 2 * (w.basicCharge b * smCharge f.2) ≤ smCharge f.2 ^ 2
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim matches what `Result` says: for every charged fermion there is a constituent b with 2·q_b·Q ≤ Q², i.e. q_b/Q ≤ 1/2. The worked bounds are correct: electron q ≥ −1/2, up quark q ≤ 1/3, down quark q ≥ −1/6. "Some fraction of the charge is always spread out or cancelled" is loose wording, but the formal claim isn't overstated.
- **FROM_WILD.** This is just the averaging (pigeonhole) principle: a multiset of n ≥ 2 rationals summing to Q ≠ 0 has an element with q/Q ≤ 1/n ≤ 1/2.
  - The only part of the hypothesis it uses is "card ≥ 2", which is just the definition of "composite". The physical content of the preon idea plays no role.
  - The half that makes it a preon hypothesis, "fewer basic species than fermion species", is never used.
  - The proof says it doesn't use pigeonhole, but averaging over n terms is pigeonhole.
  - The conclusion is physically empty. Any constituent that is neutral or has the opposite sign satisfies it, and rishon V/V̄ (q = 0) do so trivially. It rules out nothing that a composite model would actually propose. No preon model gives a particle constituents that each carry more than half its charge with the same sign, because those charges couldn't add up to Q.
  - It is a special case of elementary arithmetic applied to the modelling assumption `charge_add`, so it is not a consequence of the wild hypothesis.
- **NOVELTY.** The search did not find this exact statement written down as a result about preons. That's expected, because it is a trivial corollary of the averaging principle and the standard additive-charge setup of preon models (Harari–Shupe rishons: charges 1/3 and 0). The underlying mathematics is textbook, so I'm calling it KNOWN.
- **Verdict:** not worth keeping.

Sources:
- [Preon (Wikipedia)](https://en.wikipedia.org/wiki/Preon)
- [A holographic charged preon model (arXiv:0801.3670)](https://arxiv.org/pdf/0801.3670)
- [arXiv:1302.2118](https://export.arxiv.org/pdf/1302.2118)
- [A topological model of composite preons (hep-ph/0503213)](https://arxiv.org/pdf/hep-ph/0503213)
- [Composite Leptons and Quarks from Hexad Preons (arXiv:1112.0181)](https://arxiv.org/pdf/1112.0181)
