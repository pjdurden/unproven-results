# Composite fermions must contain a constituent carrying at most half the fermion's charge

- Hypothesis: #69 Quarks and electrons are composite ([file](../../hypotheses/069-quarks-and-electrons-are-composite.md), [Lean](../../formal/H069.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [069-composite-fermions-must-contain-a-constituent-carrying-at-mo-try2.lean](069-composite-fermions-must-contain-a-constituent-carrying-at-mo-try2.lean)

## Result
In every world where the preon hypothesis holds, each quark and lepton contains at least one basic constituent that carries at most half of that fermion's electric charge, measured in the direction of that charge. Write q for the fermion's charge and c for the constituent's charge. The condition is c·q ≤ q²/2:
- for an up quark (q = 2/3), some constituent has charge at most 1/3;
- for a down quark (q = -1/3), some constituent has charge at least -1/6;
- for an electron (q = -1), some constituent has charge at least -1/2.

So no quark or lepton can have all of its charge concentrated in each of its parts. Elementary fermions break this rule: an elementary up quark is a single field of charge 2/3.

## How it follows from the hypothesis
1. Fix a fermion f with charge q. Suppose the result fails, so every constituent b of f has c(b)·q > q²/2.
2. Every fermion has nonempty content, so pick a constituent x and write content f = x :: t.
3. Charge adds up over constituents, so the sum of c(b)·q over the content is q·q = q².
4. A lemma, proved by induction on multisets, says: if every term is at least a, then the sum is at least card·a. Applied to the rest t, it gives Σ_t c·q ≥ card(t)·q²/2.
5. Compositeness (the wild part, card ≥ 2) gives card(t) ≥ 1. Since q² ≥ 0, this means card(t)·q²/2 ≥ q²/2.
6. Putting these together: q² = c(x)·q + Σ_t c·q > q²/2 + q²/2 = q². That is a contradiction.

## Why the hypothesis is needed
In the Standard-Model-like `elementaryWorld`, the up quark is one basic field of charge 2/3. Its only constituent gives (2/3)(2/3) = 4/9, which is more than (2/3)²/2 = 2/9, so the result fails there. The proof uses compositeness (at least two constituents) in a real way. With a single constituent, step 5 fails, because card(t) = 0.

```lean
/-- In every quark and lepton, some basic constituent carries at most half of the
fermion's charge, in the direction of that charge: c * q ≤ q^2 / 2. -/
def Result (w : World) : Prop :=
  ∀ f : Fermion, ∃ b ∈ w.content f,
    w.basicCharge b * smCharge f.2 ≤ smCharge f.2 ^ 2 / 2
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English text states the Lean `Result` correctly: for every fermion f, some constituent b satisfies c(b)·q ≤ q²/2. The worked examples check out: u gives c ≤ 1/3, d gives c ≥ −1/6, e⁻ gives c ≥ −1/2. The phrase "all of its charge concentrated in each of its parts" is vague but adds no new claim. The neutrino case (q = 0) is trivial, since 0 ≤ 0 always holds. The English does present this as a constraint on composite fermions, which overstates it (see FROM_WILD). On the strict question of whether it claims more than `Result`, it doesn't.
- **FROM_WILD: no.** Once you have charge additivity (a modelling assumption) and card ≥ 2, the result is just averaging. If n ≥ 2 numbers xᵢ = cᵢ·q sum to q², the smallest is at most q²/n ≤ q²/2. That is pigeonhole, a known piece of maths. It says nothing physical about preons.
  - Only the "≥ 2 constituents" half of the hypothesis is used. The "fewer basic species than fermion species" conjunct, which is the actual preon content ("fewer, more basic particles"), plays no part.
  - "Composite" is used only as "at least two summands". So the Result is basically a restatement of "composite" in arithmetic form: a sum of at least two parts has a part no bigger than half the total.
  - It gives no physical constraint. Any constituent with charge 0, or with charge opposite in sign to q, satisfies it at once. Rishon V, ordinary uud/udd hadron content, and even an electron modelled as (e⁻ + neutral) all qualify.
  - The `elementaryWorld` contrast only shows that card = 1 breaks the averaging. It does not show the wild part is doing real work.
- **NOVELTY: known.** This is elementary pigeonhole/averaging. In physics, the idea that composite charges come from additive fractional constituent charges is the starting point of preon models. Harari–Shupe rishons (T = +1/3, V = 0) already have neutral or sub-half constituents in every composite. I found no publication stating this exact inequality, but that's because it's too trivial to state, not because it's new.
- **Verdict: discard.** It's a trivial arithmetic consequence of "≥ 2 summands", it doesn't use the "fewer species" conjunct, and it has no physical content.

Search used: "preon model constituent charges fractional sum to quark charge rishon model T V charges 1/3".

Sources:
- [Rishon model (Wikipedia)](https://EN.wikipedia.com/wiki/Rishon_model)
- [Harari, "A schematic model of quarks and leptons"](https://www.weizmann.ac.il/particle/harari/sites/particle.harari/files/uploads/schematic_model_of_quarks_and_leptons.pdf)
- [Harari & Seiberg, Nucl. Phys. B 204](https://www.weizmann.ac.il/particle/harari/sites/particle.harari/files/uploads/nuclear_physicsb_vol204.pdf)
- [The Harari–Shupe Observation without Preons (arXiv:1503.07773)](https://arxiv.org/pdf/1503.07773)
- [Matter, Space, and Rishons (arXiv:2310.02303)](https://arxiv.org/pdf/2310.02303)
