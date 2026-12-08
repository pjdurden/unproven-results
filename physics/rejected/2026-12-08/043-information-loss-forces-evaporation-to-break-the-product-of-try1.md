# Information loss forces evaporation to break the product of states

- Hypothesis: #43 Black holes really destroy information ([file](../../hypotheses/043-black-holes-really-destroy-information.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [043-information-loss-forces-evaporation-to-break-the-product-of-try1.lean](043-information-loss-forces-evaporation-to-break-the-product-of-try1.lean)

## Result
If black-hole evaporation sends some normalised pure state to a mixed state, then the evaporation map is not multiplicative. There are matrices A and B with evap(A·B) ≠ evap(A)·evap(B). In other words, information-destroying evaporation cannot be an algebra homomorphism of the matrix algebra. Unitary evolution ρ ↦ UρU† is multiplicative, and so is any other *-automorphism. The failure appears already for A = B = |ψ⟩⟨ψ|.

## How it follows from the hypothesis
1. The hypothesis gives a ψ with ⟨ψ|ψ⟩ = 1 and purity(evap P) < 1, where P = |ψ⟩⟨ψ|.
2. Normalisation gives Σₖ ψ̄ₖψₖ = 1. Expanding entries then shows P·P = P (`pureState_mul_self`) and Tr P = 1 (`pureState_trace`).
3. Assume evap(P·P) = evap(P)·evap(P). Since P·P = P, this means evap(P) = evap(P)².
4. Then purity(evap P) = Re Tr(evap(P)²) = Re Tr(evap P). Trace preservation turns this into Re Tr P, which equals 1.
5. That contradicts purity(evap P) < 1. So the pair (P, P) is a witness of non-multiplicativity.

## Why the hypothesis is needed
In `unitaryWorld` the evolution is the identity, which is multiplicative. So the Result fails there. Linearity, trace preservation and positivity alone do not stop the evolution from respecting products. The pure-to-mixed step is what rules it out: it is exactly the step that makes evap(P) stop being idempotent.

```lean
/-- Evaporation fails to respect products: it is not an algebra homomorphism. -/
def Result (w : World) : Prop :=
  ∃ A B : Matrix (Fin w.n) (Fin w.n) ℂ, w.evap (A * B) ≠ w.evap A * w.evap B
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English says evap is not multiplicative: some A, B have evap(AB) ≠ evap(A)evap(B). That is exactly what `Result` says. The extra English statements are commentary, not part of the formal claim: unitary evolution and *-automorphisms are multiplicative, and the witness is A = B = P. One small stretch: "not an algebra homomorphism" is slightly weaker than "not multiplicative", but it follows from it, so this is acceptable.
- **From wild: no.** The physical claim (information loss) does no work in the proof. Inside the model, the hypothesis just means "evap sends some pure state to a mixed one", which amounts to "evap is not unitary". The proof is a few lines of standard linear algebra:
  1. P = |ψ⟩⟨ψ| is idempotent with trace 1.
  2. If evap were multiplicative, evap(P) would also be idempotent.
  3. Then Tr(evap(P)²) = Tr(evap(P)) = Tr(P) = 1, so the output is pure. That contradicts the hypothesis.
  
  So the result is just the contrapositive of "multiplicative maps send idempotents to idempotents". This is a special case of a standard fact: positive, trace-preserving maps on Mₙ that respect products are *-automorphisms, which on Mₙ means unitary conjugation (Skolem–Noether). Read that way, "pure → mixed ⇒ not an automorphism" is the hypothesis restated in algebraic language. Positivity is never used, and nothing physical about black holes enters, so any non-unitary channel would give the same result. Also, the `notAlways` example only shows the hypothesis is needed in a 1-dimensional identity world. That is a trivial example of necessity.
- **Novelty: known.** Multiplicative domains of quantum channels are a standard object (Choi; Choi–Johnston–Kribs). Unitary channels have the whole matrix algebra as their multiplicative domain, so a non-unitary channel being non-multiplicative is textbook material. My one search did not find a source stating "trace-preserving + multiplicative ⇒ unitary conjugation" word for word. I'm treating that as standard operator algebra (Skolem–Noether for unital *-homomorphisms on Mₙ), not as something the search confirmed. Either way, the specific idempotent argument is elementary and not new.
- **Verdict:** Not worth keeping. It is an elementary restatement of "non-unitary" with no physical content.

Sources:
- [Choi, Johnston, Kribs – multiplicative domains and unitarily correctable codes, arXiv:0811.0947](https://www.arxiv.org/abs/0811.0947)
- [Multiplicative domain poster (Utah)](https://www.sci.utah.edu/~macleod/latex/multiplicative_domain_poster/poster.pdf)
- [Entanglement breaking rank via multiplicative domains, arXiv:2211.11909](https://arxiv.org/pdf/2211.11909)
- [arXiv:1701.06205](https://arxiv.org/abs/1701.06205v4)
- [arXiv:2609.13087, App. B](https://arxiv.org/pdf/2609.13087)
- [Unruh–Wald, arXiv:1703.02140](https://arxiv.org/abs/1703.02140)
