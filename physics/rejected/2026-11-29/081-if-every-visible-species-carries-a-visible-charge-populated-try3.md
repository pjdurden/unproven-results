# If every visible species carries a visible charge, populated dark matter couples to a force no visible particle feels

- Hypothesis: #81 A mirror universe shares our space ([file](../../hypotheses/081-a-mirror-universe-shares-our-space.md), [Lean](../../formal/H081.lean))
- Date: 2026-11-29
- Status: REJECTED
- Lean: [081-if-every-visible-species-carries-a-visible-charge-populated-try3.lean](081-if-every-visible-species-carries-a-visible-charge-populated-try3.lean)

## Result
Suppose every visible (ordinary) species couples to at least one visible force with a nonzero charge, as in the Standard Model. Then there is a dark (non-ordinary) species q with positive cosmological abundance, together with a non-visible force g, such that:

1. q couples to g with a nonzero charge, so q is charged and self-interacting;
2. no visible species couples to g, so g is a hidden force;
3. q does not couple to any visible force, so q is dark.

Put simply: if mirror matter is the dark matter, the dark matter cannot be a collisionless, neutral gas. Some species that is actually present in the cosmos carries a charge under a gauge force that ordinary matter cannot feel. Nothing in the result asks for the charge to be the same as a visible one. The only claims are that it exists, that it is nonzero, and that the force is invisible to ordinary matter.

## How it follows from the hypothesis
1. Under the hypothesis, the twins' total abundance ∑_{p ∈ ordinary} abundance(σ p) equals the dark-matter density, and observation says that density is positive. If every twin had abundance at most 0, the sum would be at most 0 (`Finset.sum_nonpos`), which is a contradiction. So some ordinary p has a twin σ p with positive abundance.
2. That twin σ p is non-ordinary, because twins lie in species \ ordinary.
3. By the premise, p has a nonzero charge under some visible force f. The mirror force τ f is non-visible, because mirror forces lie in forces \ ordinaryForces.
4. Charge matching gives charge(σ p, τ f) = charge(p, f) ≠ 0. So the populated dark species is charged under τ f.
5. Ordinary particles are blind to mirror forces. Applying this to every ordinary p' with the same f gives charge(p', τ f) = 0, so τ f is hidden from all visible matter.
6. Twins are blind to ordinary forces. Applying this to σ p with every visible f' gives charge(σ p, f') = 0.

The proof uses the abundance clause, the positivity of dark matter, the non-ordinary membership of both twins and mirror forces, the charge-matching clause, and both blindness clauses. This is the full mirror structure, not just the mass and abundance bookkeeping.

## Why the hypothesis is needed
Take a world with species {0, 1}, visible species {0}, one force {0} that is visible, every charge equal to 1, and the dark density carried by species 1. Every visible species is charged, so the premise holds. But there is no non-visible force at all, so no dark species can couple to a hidden force and the Result fails. A world with ordinary physics and generic dark matter therefore does not force the dark matter to be self-interacting. The mirror hypothesis does.

```lean
/-- If every visible species carries some nonzero visible charge, then some populated
dark species is charged under a non-visible force that no visible species feels, while
itself feeling no visible force. -/
def Result (w : World) : Prop :=
  (∀ p ∈ w.ordinary, ∃ f ∈ w.ordinaryForces, w.charge p f ≠ 0) →
    ∃ q ∈ w.species \ w.ordinary, 0 < w.abundance q ∧
      ∃ g ∈ w.forces \ w.ordinaryForces,
        w.charge q g ≠ 0 ∧
        (∀ p ∈ w.ordinary, w.charge p g = 0) ∧
        (∀ f ∈ w.ordinaryForces, w.charge q f = 0)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The three numbered conclusions do match `Result`. The rest of the English says more than `Result` does.
  - It says "q is charged and self-interacting." `Result` only gives a nonzero charge `charge q g ≠ 0`. The model has no dynamics, no scattering and no self-interaction.
  - It says "the dark matter cannot be a collisionless, neutral gas." `Result` does not say that. It says one populated dark species has a nonzero charge under a hidden force. That fits a dark sector that is neutral overall, such as mirror hydrogen built from charged mirror protons and electrons. Nothing in the model is about the bulk being neutral or collisional.
  - The counterexample in "Why the hypothesis is needed" says "every charge equal to 1." The `notAlways` world actually uses charge ≡ 0. This error is minor, but the description is still wrong.
- **FROM_WILD:** `Result` just unpacks the definitions in `Hypothesis`. The hypothesis states directly that twins σp are non-ordinary, that mirror forces τf are non-visible, that charge(σp, τf) = charge(p, f), that the two sectors are blind to each other's forces, and that Σ abundance(σp) = dmDensity > 0. The only extra step is "a positive sum has a positive term," via `Finset.sum_nonpos`. Then the premise "every visible species is charged" is passed through the charge-matching clause. This is a restatement of what "every particle has a mirror twin with its own forces" means. Saying that hypothesis-free worlds fail only shows the clauses are used. It does not show that anything follows beyond what the definition says. A substantive result would need some non-definitional content.
- **NOVELTY:** That mirror dark matter is charged under a hidden copy of the SM gauge group, with mirror electromagnetism, and is therefore self-interacting and dissipative, is the defining feature of the model. Foot calls it "dissipative and self-interacting" directly.
  - Searched: "mirror dark matter dissipative self-interacting mirror photon Foot"
  - [arXiv:1208.6022](https://arxiv.org/abs/1208.6022): Foot, mirror DM kinetic mixing and the CMB. Calls mirror DM dissipative and self-interacting.
  - [arXiv:1401.3965](https://arxiv.org/pdf/1401.3965): Foot, review "Mirror dark matter: Cosmology, galaxy structure and direct detection." The hidden sector is an exact copy of the SM.
  - [arXiv:1707.02528](https://export.arxiv.org/abs/1707.02528): later work on dissipative mirror DM halos.
- **Verdict:** Not worth keeping. It is a definitional tautology, and the English overclaims it.
