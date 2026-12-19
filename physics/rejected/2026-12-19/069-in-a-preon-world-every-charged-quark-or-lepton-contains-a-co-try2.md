# In a preon world, every charged quark or lepton contains a constituent carrying at most half of its charge

- Hypothesis: #69 Quarks and electrons are composite ([file](../../hypotheses/069-quarks-and-electrons-are-composite.md), [Lean](../../formal/H069.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [069-in-a-preon-world-every-charged-quark-or-lepton-contains-a-co-try2.lean](069-in-a-preon-world-every-charged-quark-or-lepton-contains-a-co-try2.lean)

## Result
Assume quarks and leptons are made of preons. Take any quark or lepton f with observed charge Q. Then f contains a basic constituent b whose charge q satisfies q·Q ≤ Q²/2. For a charged fermion, this means at least one constituent carries no more than half of the fermion's charge, measured in the direction of that charge. Concretely:
- every up-type quark contains a constituent of charge at most +1/3;
- every down-type quark contains one of charge at least -1/6;
- every charged lepton contains one of charge at least -1/2.

So a charged fermion cannot be built only from large charge chunks of its own sign. Either some constituent carries a small share of the charge, or some constituent has zero charge or the opposite sign. A model like "u = (+2/3) + (+2/3) + (-2/3)" is allowed only because the -2/3 piece has the opposite sign. A model using only same-sign pieces, each above +1/3, is ruled out. For the neutrino (Q = 0) the statement holds trivially.

## How it follows from the hypothesis
1. Fix a fermion f with charge Q and constituent multiset s. Suppose the result fails, so every constituent b in s has Q²/2 < q_b·Q.
2. Map s to the multiset S of the values q_b·Q. S is nonempty (`content_ne`), and every element of S is above Q²/2.
3. Averaging lemma, proved by induction on multisets: if a nonempty multiset of rationals has every element above c, then card·c < sum. So card(s)·Q²/2 < sum(S).
4. Charge additivity (`charge_add`) and pulling out the common factor Q give sum(S) = (Σ q_b)·Q = Q·Q.
5. The hypothesis gives card(s) ≥ 2, so card(s)·Q²/2 ≥ Q². With step 3 this gives Q² < Q², a contradiction.

## Why the hypothesis is needed
In the Standard-Model-like `elementaryWorld`, the up quark is a single basic field of charge 2/3. Its only constituent gives (2/3)(2/3) = 4/9, which is not ≤ (2/3)²/2 = 2/9, so the result fails there. The result depends on the preon claim that every fermion has at least two constituents. That claim is what turns charge additivity into a forced split of the charge.

```lean
/-- Every quark and lepton (charge Q) contains a basic constituent of charge q with
q·Q ≤ Q²/2: a constituent carrying at most half of its charge, in its charge's direction. -/
def Result (w : World) : Prop :=
  ∀ f : Fermion, ∃ b ∈ w.content f, w.basicCharge b * smCharge f.2 ≤ smCharge f.2 ^ 2 / 2
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: Match: I checked Result against each bullet. For the up quark, q·(2/3) ≤ 2/9 gives q ≤ 1/3. For the down quark, q·(−1/3) ≤ 1/18 gives q ≥ −1/6. For the charged lepton, −q ≤ 1/2 gives q ≥ −1/2. For the neutrino it reduces to 0 ≤ 0. The "same sign, each above |Q|/2" reading is just the contrapositive. Result is stated for every World, not only preon worlds, but the English adds nothing that Result doesn't say. From_wild: Result uses only two things, "card ≥ 2" and the modelling assumption charge_add. It never uses the part that actually makes preons distinctive: fewer basic species than fermion species, and generations as excitations. Once you allow ≥2 constituents whose charges add up, the result is just "the minimum is at most the mean", applied to n ≥ 2 rationals that sum to Q: some term is at most Q/n ≤ Q/2 in Q's direction. That is elementary averaging, i.e. pigeonhole. The hypothesis does matter, since elementaryWorld fails the result, but only through the trivial fact that a split exists. The physics gets nothing from it: every composite model with additive charge, rishons included, already sits inside this bound. Hostile verdict: this is a decorative use of a wild hypothesis to prop up a triviality. Not worth keeping. Novelty: additive fractional constituent charges are the defining feature of preon models. Rishon T = +1/3 and V = 0 already put every quark and lepton within the bound by construction, so nothing new is found. Search: "preon models constituent charges fraction of quark charge rishon charge 1/3 additive". Sources: https://en.wikipedia.org/wiki/Preon ; https://arxiv.org/pdf/0803.0223 ; https://arxiv.org/pdf/2605.28608 ; https://arxiv.org/pdf/hep-ph/0503213
