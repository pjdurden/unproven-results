# Each composite quark or lepton contains a constituent carrying at most half its charge

- Hypothesis: #69 Quarks and electrons are composite ([file](../../hypotheses/069-quarks-and-electrons-are-composite.md), [Lean](../../formal/H069.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [069-each-composite-quark-or-lepton-contains-a-constituent-carryi-try2.lean](069-each-composite-quark-or-lepton-contains-a-constituent-carryi-try2.lean)

## Result
If the preon hypothesis holds, every quark and lepton f with charge Q contains a basic constituent with charge q such that Q·q ≤ Q²/2. For a charged particle, this means at least one constituent carries no more than half of the particle's charge in the direction of that charge. That constituent may also carry charge of the opposite sign. Concretely:
- the electron must contain a constituent with charge ≥ −1/2;
- the up quark must contain one with charge ≤ 1/3;
- the down quark must contain one with charge ≥ −1/6.

So no charged quark or lepton can be built only from pieces that each carry more than half of its charge. For example, an electron made entirely of objects with charge −2/3 or −1 is ruled out. The bound fails in the Standard Model picture, where the electron is its own only constituent and carries all of its charge.

## How it follows from the hypothesis
1. Fix a fermion f with charge Q. The charges of its constituents form a multiset t. Charge additivity says t sums to Q. Every fermion has content, so t is not empty.
2. Suppose the result fails. Then every constituent charge x satisfies Q·x > Q²/2. Lemma `key` proves by induction on the multiset that if every element of a nonempty multiset satisfies c < Q·x, then card(t)·c < Q·sum(t).
3. Take c = Q²/2 and use sum(t) = Q. This gives card(t)·Q²/2 < Q².
4. The compositeness clause of the hypothesis gives card(t) ≥ 2. Since (card(t) − 2)·Q² ≥ 0, we get card(t)·Q²/2 ≥ Q². This contradicts step 3.

## Why the hypothesis is needed
In `elementaryWorld` every fermion is a single basic field that carries its own charge. Take the electron. Its only constituent has q = −1, so Q·q = 1, which is greater than Q²/2 = 1/2. The Result therefore fails there. The proof uses only the "at least two constituents" clause, which is the claim that these particles have insides. It never uses the "fewer species" counting clause.

```lean
/-- Every quark and lepton contains a basic constituent whose charge q satisfies
Q·q ≤ Q²/2, where Q is the particle's charge: some constituent carries at most half of
the particle's charge in the direction of that charge. -/
def Result (w : World) : Prop :=
  ∀ f : Fermion, ∃ b ∈ w.content f,
    smCharge f.2 * w.basicCharge b ≤ smCharge f.2 ^ 2 / 2
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English matches `Result`. I checked the three worked bounds. For the electron (Q = −1) it gives q ≥ −1/2, for the up quark (Q = 2/3) q ≤ 1/3, and for the down quark (Q = −1/3) q ≥ −1/6. The text also correctly allows a constituent of opposite sign. The headline "carrying at most half its charge" is loose, but the body states the inequality exactly. For the neutrino (Q = 0) the Result reads 0 ≤ 0, which holds in every world. The English doesn't overclaim there.
- **FROM_WILD (NO):**
  - **It is just averaging.** The nonempty constituent charges sum to Q (charge additivity, a modelling assumption). So min Q·x ≤ Q·(Q/n) = Q²/n, and n ≥ 2 gives Q²/n ≤ Q²/2.
  - **The physics input is only "more than one piece".** The theorem is "the minimum is at most the mean" plus "n ≥ 2".
  - **It is almost a restatement of compositeness.** For a charged fermion, the Result fails exactly when every constituent has Q·x > Q²/2. A lone constituent that carries all the charge is the standard case of that. So the Result is a weak shadow of card ≥ 2, reached through elementary arithmetic.
  - **The distinctive preon content is never used.** The "fewer, more basic species" clause, the generations-as-excitations idea and the compositeness scale all go unused, as the writeup itself admits. The hypothesis enters only through the bare "at least two constituents" clause, together with charge additivity.
  - **No physical consequence.** It says nothing testable. The ~7 TeV contact-interaction limit and form factors are untouched, and every known preon model (rishons, Pati–Salam preons) satisfies the bound trivially.
- **NOVELTY (KNOWN):** No paper states this particular inequality. But it is the averaging (pigeonhole) principle applied to the charge-sum rule that every preon paper uses, e.g. constituent charges adding up to the composite charge. Harari's rishon charges (±1/3, 0) satisfy it by construction. It is not a new result, so it's not worth keeping.
- **Search:** "preon model constituent charge at most half of quark charge averaging bound composite fermion". Sources:
  - [Preon (Wikipedia)](https://en.wikipedia.org/wiki/Preon)
  - [Harari, schematic model of quarks and leptons](https://www.weizmann.ac.il/particle/harari/sites/particle.harari/files/uploads/schematic_model_of_quarks_and_leptons.pdf)
  - [Why quarks cannot be fundamental particles](https://arxiv.org/pdf/hep-ph/0411313)
  - [Preons and LEP data](https://arxiv.org/pdf/0712.3342)
  - [Leptons/quarks as bound states of a fermion and a scalar](https://arxiv.org/pdf/0909.3646)
