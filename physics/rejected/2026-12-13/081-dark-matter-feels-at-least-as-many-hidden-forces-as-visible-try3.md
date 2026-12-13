# Dark matter feels at least as many hidden forces as visible matter feels visible ones

- Hypothesis: #81 A mirror universe shares our space ([file](../../hypotheses/081-a-mirror-universe-shares-our-space.md), [Lean](../../formal/H081.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [081-dark-matter-feels-at-least-as-many-hidden-forces-as-visible-try3.lean](081-dark-matter-feels-at-least-as-many-hidden-forces-as-visible-try3.lean)

## Result
Count the visible gauge forces that act on at least one visible particle. Then count the forces outside the visible set that act on at least one dark (non-ordinary) species and on no visible species. The second number is at least as large as the first. So dark matter interacts through its own set of forces that ordinary matter cannot feel, and that set is at least as large as the set of visible forces in use. Dark matter therefore cannot be collisionless or inert. If even one visible force acts on anything, dark matter has its own interaction that ordinary matter cannot couple to directly.

## How it follows from the hypothesis
1. Unpack the hypothesis. This gives the twin map σ and the mirror-force map τ. It also gives these facts: τ is injective on the visible forces, twins are dark species, mirror forces lie outside the visible forces, and the charge relations hold.
2. Send each active visible force f to τ f. Because f is active, some visible particle p has charge p f ≠ 0.
3. By the hypothesis on τ, τ f is not a visible force.
4. The twin σ p is a dark species. Its charge under τ f equals charge p f, which is nonzero, so τ f acts on dark matter.
5. Ordinary particles are blind to mirror forces, so every visible particle q has charge q (τ f) = 0. So τ f is hidden from visible matter.
6. τ is injective on all visible forces, so it is injective on the active ones too. An injective map from the active visible forces into the hidden dark forces gives the inequality between their counts (`Finset.card_le_card_of_injOn`).

## Why the hypothesis is needed
Take a world with species {0, 1}, visible species {0}, and a single force 0, which is visible. Every charge equals 1. Visible force 0 acts on visible particle 0, so there is one active visible force. There are no non-visible forces, so there are zero hidden dark forces, and Result fails. This world still meets every World axiom, including positive dark matter (species 1). So the theorem depends on the mirror sector having its own forces and on ordinary matter being blind to them. The data of a world alone do not give it.

```lean
open Classical in
/-- Visible forces that act on at least one visible particle. -/
def activeVisibleForces (w : World) : Finset ℕ :=
  w.ordinaryForces.filter (fun f => ∃ p ∈ w.ordinary, w.charge p f ≠ 0)

open Classical in
/-- Non-visible forces that act on at least one dark species and on no visible species. -/
def hiddenDarkForces (w : World) : Finset ℕ :=
  (w.forces \ w.ordinaryForces).filter (fun g =>
    (∃ d ∈ w.species \ w.ordinary, w.charge d g ≠ 0) ∧ ∀ q ∈ w.ordinary, w.charge q g = 0)

/-- Dark matter feels at least as many forces invisible to ordinary matter as there are
visible forces acting on ordinary matter. -/
def Result (w : World) : Prop :=
  (activeVisibleForces w).card ≤ (hiddenDarkForces w).card
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH fails because the English says more than Result does.** Result only says: the number of visible forces with a nonzero charge on some visible species is at most the number of non-visible forces that (a) give some non-ordinary species a nonzero charge and (b) give every ordinary species zero charge. Three problems with the English:
  - "Dark matter therefore cannot be collisionless or inert" is not in Result. A nonzero `charge` on a label says nothing about collisions, self-scattering or dynamics.
  - The dark species that carries the charge can have zero `abundance`. Only the sum of twin abundances is fixed to `dmDensity`, so the "dark matter" that feels the force may not be any of the actual dark matter density.
  - The claim to be the same size as "the set of visible forces in use" is just a count of labels with a nonzero coupling. Nothing about the forces' strength or physics enters.
- **FROM_WILD fails because Result restates the Hypothesis.** The Hypothesis already supplies an injective τ that sends each visible force to a non-visible force. It also says twins copy their partners' charges under τ f, and ordinary particles have zero charge under τ f. Result just counts the image of τ, using `Finset.card_le_card_of_injOn`. The physics in the hypothesis ,  mirror matter being the dark matter, equal masses, neutron oscillation, mirror stars ,  plays no part. Only the "mirror forces exist and ordinary matter is blind to them" clause is used, and that clause is the conclusion. The counterexample in "Why the hypothesis is needed" only shows that the World axioms don't force Result. It doesn't show anything non-trivial is derived.
- **NOVELTY: this is known.** It is a built-in feature of mirror models: the hidden sector is an exact copy of the Standard Model, with its own gauge forces, including an unbroken U(1)′ mirror electromagnetism. That's why mirror dark matter is described as self-interacting and dissipative, with kinetic mixing (ε ~ 10⁻⁹) as the only extra link to ordinary matter. This was found with one search ("mirror dark matter self-interacting dissipative mirror photon Foot Volkas"). Sources: [Foot review, arXiv:1401.3965](https://arxiv.org/pdf/1401.3965); [ar5iv version](https://ar5iv.arxiv.org/html/1401.3965); [Foot & Volkas, astro-ph/0407522](https://arxiv.org/pdf/astro-ph/0407522); [arXiv:1306.1305](https://www.arxiv.org/pdf/1306.1305); [Dissipative hidden sector DM, arXiv:1409.7174](https://arxiv.org/pdf/1409.7174); [Foot CERN talk](https://indico.cern.ch/event/338929/attachments/664193/912995/Robert_Foot.pdf); [arXiv:1707.02528](https://ar5iv.arxiv.org/html/1707.02528).
- **Verdict: don't keep it.** Result is a counting restatement of the definition of mirror forces, and the English adds a physical claim ("cannot be collisionless") that Result does not support.
