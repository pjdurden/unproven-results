# Local rigidity of planar central configurations

- Hypothesis: #97 Finiteness of central configurations ([file](../../hypotheses/097-finiteness-of-central-configurations.md), [Lean](../../formal/H097.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [097-local-rigidity-of-planar-central-configurations-try2.lean](097-local-rigidity-of-planar-central-configurations-try2.lean)

## Result
Fix any positive masses for the planar n-body problem and any collision-free configuration x. Then x has a neighbourhood U in configuration space with this property: for every central configuration y in U, the mutual distances of y are exactly proportional to those of x. That is, there is some t > 0 with ‖y i − y j‖ = t·‖x i − x j‖ for all i, j.

So central configurations cannot pile up near a collision-free configuration unless they are rescalings of that configuration's own shape. In particular, no central configuration can be deformed continuously into a central configuration of a different shape.

## How it follows from the hypothesis
1. Define the total mutual distance D(x) = Σ_{i,j} ‖x i − x j‖. Define the shape map shape(x)_{ij} = ‖x i − x j‖ / D(x).
2. The shape map does not change under a similarity. If x = a·R(y) + b, then every distance and D are all multiplied by |a| ≠ 0, so the ratios stay the same (`shape_similar`).
3. The Hypothesis gives a finite set S such that every central configuration is similar to a member of S. By step 2, the shape of every central configuration lies in the finite set V = shape(S).
4. Assume there are at least two bodies. If x is injective, then D(x) > 0 (`pairDist_pos`). So the shape map is continuous at x, because it is a quotient of continuous functions whose denominator is nonzero.
5. The set V \ {shape x} is finite, so it is closed. Its complement is an open set that contains shape x. The preimage U of that complement under the shape map is a neighbourhood of x.
6. Let y be a central configuration in U. By step 3, shape y lies in V. By the choice of U, shape y is not in V \ {shape x}. So shape y = shape x. Clearing denominators gives ‖y i − y j‖ = (D(y)/D(x))·‖x i − x j‖. Here D(y) > 0 because y is injective.
7. If there is at most one body, every distance is 0, so t = 1 works.

## Why the hypothesis is needed
It is not known in general whether central configurations are isolated up to similarity. Degenerate central configurations exist, and at those points the implicit function theorem does not give local rigidity. Proving this result outright would rule out continuous families of central configurations for every n and every choice of positive masses, which is a central unresolved part of Smale's sixth problem. In the proof, the finiteness from the Hypothesis is exactly what makes the set of possible shapes discrete.

```lean
/-- Local rigidity: near any collision-free planar configuration, every central
configuration has mutual distances proportional to those of that configuration. -/
def Result : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) →
    ∀ x : Fin n → Plane, Function.Injective x →
      ∃ U ∈ nhds x, ∀ y ∈ U, IsCentralConfiguration m y →
        ∃ t : ℝ, 0 < t ∧ ∀ i j, ‖y i - y j‖ = t * ‖x i - x j‖
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English says what `Result` says: for any positive masses and any collision-free x, there is a neighbourhood where every central configuration has distances exactly proportional to x's. The line "no central configuration can be deformed continuously into one of a different shape" is a real consequence, not an extra claim. Apply `Result` at each point of a path of central configurations, and a connectedness argument keeps the shape fixed. The "why the hypothesis is needed" section is commentary only.
- **From the wild part: no.**
  - **What Result really says.** If x is not a central configuration, `Result` only says central configurations can't pile up near it. That is easy: the set of central configurations is closed among collision-free configurations, and the property is preserved under similarity. So the real content is just "every central configuration is isolated up to similarity".
  - **This is a known weakening.** It is the standard "no continuum of central configurations" half of Smale's 6th problem. It follows from finiteness by a one-line topological argument: finitely many shapes form a discrete set, and the shape map is continuous. That is exactly the proof given.
  - **The hypothesis does no real work.** It isn't used in an instantiated way, but it is only used as "finite implies discrete". The result is a strictly weaker corollary of the hypothesis, not a new consequence. In the literature, finiteness and "no continua" are treated as the same open question in two strengths. Roberts' continuum with one negative mass is the standard example of what finiteness rules out. Keeping this adds nothing beyond the hypothesis itself.
- **Novelty: known.** I ran one web search. It found nothing that states the implication itself, but "finiteness rules out continua" is folklore in the field. Context the search did confirm: four bodies are settled (Hampton–Moeckel, then Albouy–Kaloshin), five bodies are settled except possibly for masses satisfying two polynomial conditions (Albouy–Kaloshin 2012), and Roberts gives a continuum for 5 bodies when a negative mass is allowed. The search also turned up a non-peer-reviewed Zenodo page claiming a full solution for all n; I couldn't verify it and haven't relied on it.
- **Verdict: not worth keeping.** It is the hypothesis restated in a weaker form.

Sources:
- [Wikipedia: Central configuration](https://en.wikipedia.org/wiki/Central_configuration)
- [On the finiteness of four-body central configurations (arXiv 2103.08906)](https://arxiv.org/pdf/2103.08906)
- [Toward finiteness of central configurations for the planar six-body problem (arXiv 2303.02853)](https://arxiv.org/pdf/2303.02853)
- [Finiteness of planar CCs of five bodies for all positive masses (arXiv 2610.16107)](https://arxiv.org/pdf/2610.16107)
- [Central Configurations with Unequal Masses: five-body exceptional cases (arXiv 2601.01165)](https://arxiv.org/pdf/2601.01165)
- [The number of planar CCs is finite when N−1 mass positions are fixed (Trans. AMS)](https://www.ams.org/tran/2001-353-01/S0002-9947-00-02568-X/)
- [Zenodo claim (unverified)](https://zenodo.org/records/19203285/files/smale6_visualization.html)
