# Preons split the charge: every quark and lepton has a constituent carrying at most half its charge

- Hypothesis: #69 Quarks and electrons are composite ([file](../../hypotheses/069-quarks-and-electrons-are-composite.md), [Lean](../../formal/H069.lean))
- Date: 2026-11-27
- Status: REJECTED
- Lean: [069-preons-split-the-charge-every-quark-and-lepton-has-a-constit-try2.lean](069-preons-split-the-charge-every-quark-and-lepton-has-a-constit-try2.lean)

## Result
In every world that satisfies the preon hypothesis, every quark and lepton f contains a basic constituent b with

  2 · q_b · Q_f ≤ Q_f²,

where Q_f is the observed charge of f and q_b is the charge of b. So every charged fermion has a constituent that carries at most half of the fermion's charge, measured in the direction of that charge. In each generation this means:
- the up quark (2/3) has a constituent with charge ≤ 1/3,
- the down quark (-1/3) has a constituent with charge ≥ -1/6,
- the electron (-1) has a constituent with charge ≥ -1/2. That constituent is neutral, positive, or carries at most half an electron charge.

For neutrinos the statement holds but says nothing. A composite quark or lepton cannot put all of its charge, or nearly all of it, on every one of its constituents. Part of the charge always has to sit on some other constituent.

## How it follows from the hypothesis
1. (Lemma `key`) Take a multiset of rationals with at least 2 entries that sum to Q. Then some entry x satisfies 2xQ ≤ Q².
   - Suppose not. Then every entry satisfies xQ > Q²/2.
   - Split off one entry x₀. The rest, t, has at least 1 entry, and x₀Q > Q²/2.
   - By `Multiset.card_nsmul_le_sum`, (Σt)·Q ≥ |t|·Q²/2. Since Q² ≥ 0 and |t| ≥ 1, this is at least Q²/2.
   - Adding the two bounds gives (x₀ + Σt)·Q > Q². But x₀ + Σt = Q, so the left side equals Q², which is a contradiction.
2. Charge additivity (`charge_add`) says the charges of f's constituents add up to Q_f.
3. The first clause of the hypothesis says f has at least 2 constituents, so the multiset of constituent charges has at least 2 entries.
4. Lemma `key` gives a constituent charge x with 2xQ_f ≤ Q_f². `Multiset.mem_map` then turns x back into a basic species b in f's content with q_b = x.

## Why the hypothesis is needed
In the Standard-Model-like `elementaryWorld`, the up quark is its own single basic field, with charge 2/3. For that one constituent, 2 · (2/3) · (2/3) = 8/9, which is greater than 4/9, so the Result fails. More generally, a fermion with a single constituent has q_b = Q_f, and 2Q_f² > Q_f² whenever the fermion is charged. The inequality can only hold once the charge is spread over at least two constituents, and the hypothesis is what rules out the single-constituent case. The argument uses charge additivity. It does not use the radius modelling assumption.

```lean
/-- Every quark and lepton has a constituent carrying at most half of its charge
(measured along that charge): `2 · q_b · Q_f ≤ Q_f²`. -/
def Result (w : World) : Prop :=
  ∀ f : Fermion, ∃ b ∈ w.content f,
    2 * (w.basicCharge b * smCharge f.2) ≤ smCharge f.2 ^ 2
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** `Result` says: for every f there is a b in `content f` with 2·q_b·Q_f ≤ Q_f². The English says the same thing: some constituent carries at most half the charge, measured in the direction of that charge. The worked numbers are right (up: q ≤ 1/3, down: q ≥ −1/6, electron: q ≥ −1/2), and it correctly says the neutrino case is empty. The closing line, "part of the charge always has to sit on some other constituent", is a loose paraphrase but doesn't claim more than `Result`. I count this as a match.
- **From the wild part: no.** The proof uses only two things:
  - the ≥2-constituents clause, which is just the definition of "composite";
  - charge additivity, which is a modelling assumption.
  
  From there it's ordinary averaging: if n ≥ 2 numbers add up to Q, the smallest one measured along Q is at most Q/n ≤ Q/2. The physically interesting part of the hypothesis is the second clause, "fewer basic species than quark and lepton species", and the proof never uses it. That clause is the only thing that ties the hypothesis to preons rather than to "anything with ≥2 parts". The radius and mass fields aren't used either.
  
  So `Result` is a basic fact about multisets, triggered by the definition of compositeness. It says nothing that depends on preons. The `elementaryWorld` counterexample only shows that a one-element sum doesn't split, which is trivial.
- **Novelty: known.** Composite models spread charge over constituents with fractional charge as a matter of course. In the Harari–Shupe rishon model, T has charge +1/3 and V has charge 0, and quarks and leptons are three-rishon states, so every charged fermion already has a constituent carrying at most a third of its charge. The averaging bound itself is folklore. Searched: "preon model constituent charges fractional rishon charge 1/3 composite quarks leptons charge sum constituents".
- **Verdict: not worth keeping.** It's simple arithmetic dressed up as physics, it skips the substantive clause of the hypothesis, and it makes no testable claim that the compositeness limits (Λ > ~7 TeV) bear on.

Sources:
- [Rishon model (Wikipedia)](https://EN.wikipedia.com/wiki/Rishon_model)
- [The Harari-Shupe preon model and nonrelativistic quantum phase space (arXiv:0803.0223)](https://arxiv.org/pdf/0803.0223)
- [arXiv hep-th/9610190](https://arxiv.org/pdf/hep-th/9610190)
- [The Harari-Shupe Observation without Preons (arXiv:1503.07773)](https://arxiv.org/pdf/1503.07773)
