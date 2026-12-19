# If evaporation loses information, the evaporation map does not respect matrix products

- Hypothesis: #43 Black holes really destroy information ([file](../../hypotheses/043-black-holes-really-destroy-information.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [043-if-evaporation-loses-information-the-evaporation-map-does-no-try1.lean](043-if-evaporation-loses-information-the-evaporation-map-does-no-try1.lean)

## Result
In any World where the hypothesis holds, the superscattering map `evap` is not multiplicative. There are matrices `A` and `B` with `evap (A * B) ≠ evap A * evap B`.

This matters because unitary evolution `ρ ↦ U ρ U†` always respects products: `U (AB) U† = (U A U†)(U B U†)`. So it is an algebra automorphism. Information loss rules out more than unitarity. It rules out every evolution that preserves the algebraic structure of matrices, including non-unitary multiplicative maps such as `ρ ↦ S ρ S⁻¹`. In particular, evaporation must turn some sharp yes/no proposition, which is a projector with `P² = P`, into something that is not a projector.

## How it follows from the hypothesis
1. The hypothesis gives a normalised vector `ψ` with `star ψ ⬝ᵥ ψ = 1` and `purity (evap |ψ⟩⟨ψ|) < 1`.
2. Lemma `pureState_idem`: normalisation makes `P = |ψ⟩⟨ψ|` idempotent, so `P * P = P`. Entrywise, `(P P)ᵢⱼ = ψᵢ (∑ₖ ψ̄ₖ ψₖ) ψ̄ⱼ = ψᵢ ψ̄ⱼ`.
3. Lemma `pureState_trace`: `Tr P = star ψ ⬝ᵥ ψ = 1`.
4. Take `A = B = P` and suppose `evap (P * P) = evap P * evap P`. Then `evap P * evap P = evap (P * P) = evap P`, so `evap P` is also idempotent.
5. By trace preservation, `purity (evap P) = Re Tr(evap P · evap P) = Re Tr(evap P) = Re Tr P = 1`.
6. This contradicts step 1, so `evap (P * P) ≠ evap P * evap P`.

## Why the hypothesis is needed
In `unitaryWorld`, `evap` is the identity map, and the identity respects every product. So `Result` fails there. Trace preservation, positivity and linearity alone cannot force the map to be non-multiplicative. Only the loss of purity does.

```lean
/-- The evaporation map fails to respect matrix multiplication: it is not an
algebra homomorphism, unlike any unitary conjugation `ρ ↦ U ρ U†`. -/
def Result (w : World) : Prop :=
  ∃ A B : Matrix (Fin w.n) (Fin w.n) ℂ, w.evap (A * B) ≠ w.evap A * w.evap B
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH.** The "## Result" sentence matches the Lean `Result` exactly: there exist A and B with `evap(A*B) ≠ evap A * evap B`. The rest of the English claims more than that:
- "Evaporation must turn some … projector into something that is not a projector." The proof does show this for P = |ψ⟩⟨ψ|, but `Result` does not state it.
- "Rules out … ρ ↦ SρS⁻¹." This is a corollary, not part of `Result`.
- "Information loss rules out more than unitarity." This is false in context, as the next section explains. Because the English overclaims, the answer is NO.

**FROM_WILD.** Two problems.

1. The step is elementary. An algebra homomorphism maps idempotents to idempotents. Trace preservation then makes `evap P` an idempotent of trace 1, which has purity 1. The contrapositive is the whole proof: "lowers purity ⇒ not multiplicative". Nothing about black holes is used. The hypothesis is only a tag saying that some map does not preserve purity.

2. "Not multiplicative" is just a restatement of "not unitary" in this model. A nonzero linear map M_n → M_n that respects products is injective, because M_n is simple. So it is an automorphism, and by Skolem–Noether it has the form ρ ↦ SρS⁻¹. Requiring it to preserve positivity and trace forces S to be a unitary up to a scalar. Under the World axioms, `Result` is therefore equivalent to "evap is not unitary conjugation". That is the hypothesis's own slogan ("evolution is not unitary"), only weakened. So the "more than unitarity" claim is empty: the non-unitary multiplicative maps ρ ↦ SρS⁻¹ that the English says are ruled out were never allowed by the World axioms.

The `unitaryWorld` counterexample only shows that the hypothesis is needed. It does not show the hypothesis carries any physics. Calling it the "superscattering" map adds no physical content, and nothing Hawking-specific (thermality, horizon, semiclassical input) appears anywhere.

**NOVELTY.** Every piece is textbook:
- Homomorphisms preserve idempotents.
- Skolem–Noether: every automorphism of M_n is inner.
- Multiplicative domains of channels, which are standard operator-algebra material going back to Choi (1974).
- Hawking's own observation that a non-unitary $-matrix does not factorise.

My search found the multiplicative-domain literature, e.g. [arXiv:1701.06205](https://arxiv.org/abs/1701.06205v4), [arXiv:1710.00427](https://arxiv.org/pdf/1710.00427v2) and [arXiv:1811.10425](https://arxiv.org/pdf/1811.10425). It did not find a source stating "channel multiplicative ⇔ unitary conjugation" in so many words. That gap reflects my one search, not novelty: the fact follows directly from Skolem–Noether plus trace and positivity preservation.

Verdict: don't keep it. It is a known algebraic fact relabelled with physics names, and its claimed significance ("more than unitarity") is wrong under its own axioms.
