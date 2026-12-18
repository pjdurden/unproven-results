# Under the preon hypothesis, two different quarks or leptons share a basic constituent

- Hypothesis: #69 Quarks and electrons are composite ([file](../../hypotheses/069-quarks-and-electrons-are-composite.md), [Lean](../../formal/H069.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [069-under-the-preon-hypothesis-two-different-quarks-or-leptons-s-try1.lean](069-under-the-preon-hypothesis-two-different-quarks-or-leptons-s-try1.lean)

## Result
In any world that satisfies the preon hypothesis, there are two different observed fermions (quarks or leptons, of any generation) that contain a common basic field. So the twelve quark and lepton species cannot be built independently of one another: at least one basic building block is shared by two different particles. Examples would be a quark and a lepton, or two generations of the same type.

## How it follows from the hypothesis
1. Every fermion's content is a non-empty multiset (`content_ne`). So we can pick one constituent `g f` for each fermion `f`.
2. Every picked constituent `g f` is one of the species actually used, so it lies in `constituentsUsed w`.
3. Suppose, for contradiction, that no two distinct fermions share a constituent. If `g a = g c`, then that species lies in both `content a` and `content c`, which forces `a = c`. So `g` is injective on all 12 fermions.
4. An injective map from the 12 fermions into `constituentsUsed w` gives `12 ≤ (constituentsUsed w).card`.
5. The hypothesis says that `(constituentsUsed w).card < 12`, the claim that there are "fewer, more basic particles". This is a contradiction.

## Why the hypothesis is needed
In the Standard-Model-like `elementaryWorld`, each fermion is its own single basic field, `{finProdFinEquiv f}`. Because `finProdFinEquiv` is injective, two distinct fermions never share a constituent, so `Result` fails there. The pigeonhole step works only because the hypothesis says there are fewer basic species than observed species.

```lean
/-- Some basic field is a constituent of two different observed quarks/leptons. -/
def Result (w : World) : Prop :=
  ∃ f₁ f₂ : Fermion, f₁ ≠ f₂ ∧ ∃ b : Fin w.nBasic, b ∈ w.content f₁ ∧ b ∈ w.content f₂
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim says there are two distinct observed fermions that share a basic constituent. That is exactly what `Result` states. The extra lines in the English ("cannot be built independently", the quark/lepton and cross-generation examples) are only gloss and illustrations. They don't add to the claim.
- **Not from the wild part.** The proof is a pigeonhole argument. It uses two things:
  1. `content_ne`, a modelling assumption that every fermion's content is non-empty;
  2. the second conjunct of the hypothesis, that fewer than 12 basic species are used.

  It never uses the wild part of the hypothesis, compositeness (`2 ≤ card (content f)` for every fermion). Drop that conjunct and the proof still goes through: 12 nonempty multisets drawn from fewer than 12 species must overlap. So `Result` is a counting consequence of "fewer species than fermions", which is a bookkeeping assumption that more or less restates the conclusion. It says nothing about whether quarks and leptons have internal structure, binding, a contact-interaction scale or radius. The physics fields in the structure (`mass`, `radius`, `pointlike_iff`, charge additivity) play no role. The elementaryWorld counterexample only shows that the cardinality clause is needed. It does not show that compositeness is needed.
- **Novelty.** Preon models are built for economy, with fewer constituents than observed species. Shared constituents are therefore true by design, for example T and V appearing in every rishon state. This is textbook material, and the result has no physics content beyond that. Not worth keeping.
- **Search:** "preon models fewer preons than quarks and leptons shared constituents economy rishon".
  - [Rishon model (Wikipedia)](https://en.wikipedia.org/wiki/Rishon_model)
  - [Preon (Wikipedia)](https://EN.wikipedia.com/wiki/Preon)
  - [Harari–Shupe model and phase space, arXiv:0803.0223](https://arxiv.org/pdf/0803.0223) calls the scheme "algebraically very economical".
  - [arXiv:hep-ph/9904493](https://arxiv.org/pdf/hep-ph/9904493)
  - [Xpreon overview (MIT)](https://web.mit.edu/redingtn/www/netadv/Xpreon.html)
