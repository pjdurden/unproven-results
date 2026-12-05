# The hidden sector has at least as many nonzero gauge couplings as the visible sector

- Hypothesis: #81 A mirror universe shares our space ([file](../../hypotheses/081-a-mirror-universe-shares-our-space.md), [Lean](../../formal/H081.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [081-the-hidden-sector-has-at-least-as-many-nonzero-gauge-couplin-try3.lean](081-the-hidden-sector-has-at-least-as-many-nonzero-gauge-couplin-try3.lean)

## Result

Take every pair (particle species, gauge force) whose coupling is nonzero. Count the pairs where both the species and the force are visible. Then count the pairs where the species is non-ordinary (dark) and the force is also non-ordinary (dark). The second count is at least as large as the first.

So the coupling table restricted to dark matter and dark forces has at least as many nonzero entries as the Standard-Model-like table. In particular, if any visible particle feels any visible force, the dark matter has gauge self-interactions through forces that ordinary matter cannot feel. Purely collisionless dark matter with no dark forces is therefore ruled out.

## How it follows from the hypothesis

1. Take the twin map σ on species and the mirror map τ on forces from the hypothesis. Send each visible coupling pair (p, f) to the pair (σ p, τ f).
2. The new pair lies in the dark-dark block. σ p is a non-ordinary species and τ f is a non-ordinary force.
3. The coupling stays nonzero. The hypothesis gives charge(σ p, τ f) = charge(p, f) ≠ 0.
4. The map on pairs is injective. If (σ p, τ f) = (σ q, τ g), then p = q because σ is injective on ordinary species, and f = g because τ is injective on ordinary forces.
5. An injective map from one finite set into another cannot shrink it. So the number of visible nonzero couplings is at most the number of dark-dark nonzero couplings (`Finset.card_le_card_of_injOn`).

## Why the hypothesis is needed

The failing world is the one from `notAlways` with every coupling set to 1. It has one visible species 0, one dark species 1 carrying all the dark matter, and a single force 0, which is ordinary. The visible block has the nonzero coupling (0, 0), so its count is 1. There is no dark force, so the dark-dark block is empty and its count is 0. This world satisfies every axiom of `World`, including positive dark matter, and the Result fails. What forces the Result is the hypothesis's claim of a full mirror copy of the forces together with mirrored couplings.

```lean
/-- Species-force pairs inside the visible sector with nonzero coupling. -/
def visibleCouplings (w : World) : Finset (ℕ × ℕ) :=
  (w.ordinary ×ˢ w.ordinaryForces).filter (fun pf => w.charge pf.1 pf.2 ≠ 0)

/-- Pairs (dark species, dark force) with nonzero coupling. -/
def darkCouplings (w : World) : Finset (ℕ × ℕ) :=
  ((w.species \ w.ordinary) ×ˢ (w.forces \ w.ordinaryForces)).filter
    (fun pf => w.charge pf.1 pf.2 ≠ 0)

def Result (w : World) : Prop :=
  (visibleCouplings w).card ≤ (darkCouplings w).card
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**1. MATCH fails.** The first paragraph of the English is a fair reading of Result: the number of nonzero visible–visible coupling pairs is at most the number of nonzero (non-ordinary species, non-ordinary force) pairs. The "In particular" paragraph claims more than Result says, in three ways:
- **"Forces that ordinary matter cannot feel."** Result says nothing about whether ordinary species couple to the non-ordinary forces. That fact, charge(p, τf) = 0, is in the Hypothesis, not in Result.
- **"The dark matter has gauge self-interactions."** Result only says some non-ordinary species has a nonzero charge. That species can have zero `abundance`, so it need not be part of the dark matter at all. Result also has no notion of an interaction between species, only couplings to forces.
- **"Purely collisionless dark matter … is ruled out."** This is a physical conclusion about dynamics that Result does not state.

**2. FROM_WILD fails.** Result is a direct restatement of the mirror clauses in the Hypothesis. The Hypothesis states outright that τ is an injective copy of the ordinary forces into non-ordinary forces and that charge(σp, τf) = charge(p, f). Result just counts the image of that copy using `card_le_card_of_injOn`, which is standard finite-set mathematics. The interesting part of the hypothesis, that mirror matter is the dark matter (the abundance sum equals dmDensity), and the mass equality are never used. The proof uses only the "a copy of the coupling table exists" clause, which is the Result in slightly different words. The `notAlways` counterexample only shows that the Hypothesis assumes this structure. It does not show that the structure was derived.

**3. NOVELTY: KNOWN.** The physics content is a basic feature of the model itself. Mirror dark matter has an unbroken mirror U(1)′ and mirror QCD, which make it self-interacting and dissipative. Foot and collaborators have stated this explicitly since the 2000s, including the 2014 review and the paper on dissipative hidden-sector dark matter. The counting inequality adds nothing beyond "the mirror sector copies the Standard Model's gauge structure."

**Verdict:** discard. It's a tautological restatement, and the English claims more than the Lean Result.

Sources:
- [Foot 2014 review, arXiv:1401.3965](https://ar5iv.arxiv.org/html/1401.3965)
- [Dissipative hidden sector dark matter, arXiv:1409.7174](https://arxiv.org/pdf/1409.7174)
- [arXiv:1306.1305](https://www.arxiv.org/pdf/1306.1305)
- [arXiv:1208.6022](https://arxiv.org/abs/1208.6022)
- [Foot & Volkas, astro-ph/0407522](https://arxiv.org/pdf/astro-ph/0407522)
