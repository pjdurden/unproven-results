# Information loss is dense: every ball of infalling vectors contains one whose radiation is not pure

- Hypothesis: #43 Black holes really destroy information ([file](../../hypotheses/043-black-holes-really-destroy-information.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [043-information-loss-is-dense-every-ball-of-infalling-vectors-co-try3.lean](043-information-loss-is-dense-every-ball-of-infalling-vectors-co-try3.lean)

## Result

Assume some normalised pure state evaporates into a mixed state. Then for every vector φ₀ in the asymptotic Hilbert space and every ε > 0, there is a vector φ with dist(φ, φ₀) < ε such that

Tr[(evap |φ⟩⟨φ|)²] ≠ ⟨φ|φ⟩².

The input |φ⟩⟨φ| has trace ⟨φ|φ⟩, and evaporation preserves trace. Any pure state with that trace has purity ⟨φ|φ⟩². So the inequality says the radiation from φ is not a pure state.

In words: information loss cannot be limited to a special or isolated set of infalling states. If one pure state loses information, the infalling pure states whose radiation stays pure form a set with empty interior. Every neighbourhood of every infalling configuration contains a state whose information is destroyed.

## How it follows from the hypothesis

1. **Gap function.** Define the real function g(φ) = Tr[(evap |φ⟩⟨φ|)²] − ⟨φ|φ⟩² on ℂⁿ, treated as a real vector space (`lossGap`).
2. **Writing out the entries.** Use the matrix units E_kl. By linearity, each entry of evap(|φ⟩⟨φ|) equals Σ_{k,l} φ_k φ̄_l · evap(E_kl)_{ij} (`pure_decomp`, `evap_pure_entry`).
3. **g is real-analytic.** The coordinates φ_k and their conjugates are real-linear, so they are real-analytic. Sums, products, real parts and squares keep this property. So every entry is real-analytic, and so are the purity Σ_{i,j} ρ_ij ρ_ji and ⟨φ|φ⟩ = Σ φ̄_i φ_i. Hence g is real-analytic on all of ℂⁿ (`an_coord`, `an_conj`, `an_re`, `an_sum`, `an_entry`, `an_G`).
4. **Proof by contradiction.** Suppose some ball B(φ₀, ε) contains only vectors whose radiation is pure. Then g is zero on that ball, so g is eventually zero near φ₀.
5. **Identity theorem.** ℂⁿ is connected, so the identity theorem for analytic functions gives g ≡ 0 everywhere.
6. **Contradiction with the hypothesis.** The hypothesis gives a unit vector ψ with g(ψ) = purity(evap |ψ⟩⟨ψ|) − 1 < 0, so g(ψ) ≠ 0. This contradicts step 5.

## Why the hypothesis is needed

If evaporation sends every pure state to a pure state, then g ≡ 0 and Result fails on every ball. Unitary evolution is one example. In the frozen `unitaryWorld` (n = 1, evap = id), the purity of |φ⟩⟨φ| is |φ₀|⁴ = ⟨φ|φ⟩² for every φ. So Result fails around the vector 0 (`needs`).

The hypothesis is used exactly once, to show that the analytic function g is not identically zero. The identity theorem then turns that one non-zero value into a non-zero value inside every open set.

```lean
open Matrix

/-- Every open ball of vectors in the asymptotic Hilbert space contains a vector `φ`
whose pure state `|φ⟩⟨φ|` is evaporated into radiation that is not pure: its purity
differs from `(⟨φ|φ⟩)²`, the purity of any pure state with the same trace. -/
def Result (w : World) : Prop :=
  ∀ (φ₀ : Fin w.n → ℂ) (ε : ℝ), 0 < ε →
    ∃ φ : Fin w.n → ℂ, dist φ φ₀ < ε ∧
      purity (w.evap (pureState φ)) ≠ (star φ ⬝ᵥ φ).re ^ 2
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English says what `Result` says. Evaporation preserves trace and maps positive semidefinite states to positive semidefinite states, so evap(|φ⟩⟨φ|) is positive semidefinite with trace ⟨φ|φ⟩. Such a state has purity ⟨φ|φ⟩² exactly when its rank is at most 1. So "purity ≠ ⟨φ|φ⟩²" correctly means "the radiation is not pure". The extra sentence about "empty interior" is just a restatement of "every ball contains such a φ". It doesn't claim more than `Result`.
- **FROM_WILD: NO. The result is ordinary mathematics plus a restatement of the hypothesis.**
  - **g is just a polynomial.** g(φ) = Tr[(evap|φ⟩⟨φ|)²] − ⟨φ|φ⟩² is a real polynomial of degree 4 in the real and imaginary parts of φ. A nonzero polynomial cannot vanish on an open set; its zero set even has measure zero. Using the analytic identity theorem is heavier machinery than needed.
  - **The hypothesis does almost no work.** It is used once, only to show that g is not identically zero. Nothing about black holes or the physics of information loss enters.
  - **Result and Hypothesis are essentially equivalent.** Suppose `Result` holds and n ≥ 1. Take φ ≠ 0 with g(φ) ≠ 0. g is homogeneous of degree 4, so ψ = φ/|φ| also has g(ψ) ≠ 0. A positive semidefinite state with trace 1 has purity at most 1, so purity(evap|ψ⟩⟨ψ|) < 1. That is the hypothesis again. When n = 0, both are false.
  - **Physically it adds nothing.** "If a channel isn't purity-preserving, then generic pure inputs come out mixed" is a standard fact about quantum channels (CPTP maps). Only isometric (unitary) channels map pure states to pure states. Nothing here is specific to black-hole evaporation.
- **NOVELTY.** One web search: "quantum channel maps pure states to pure states only if unitary or isometric; generic pure state output mixed". It found the standard background on isometric channels and on pure states becoming mixed. It found no source stating the "only if" equivalence outright; that is my own background knowledge, though it is standard. The density statement follows directly from the standard fact that a nonzero polynomial's zero set has empty interior. There is nothing new to report.
- **Verdict: not worth keeping.** It is a dressed-up generic-polynomial argument, and the physics hypothesis is decorative.

Sources:
- [Wikipedia: Quantum operation](https://en.wikipedia.org/wiki/Quantum_operation)
- [nLab: unitary quantum channel](https://ncatlab.org/nlab/show/unitary+quantum+channels)
- [arXiv:1511.05532, Degradable channels using pure-to-product-of-pure isometries](https://www.arxiv.org/abs/1511.05532)
- [arXiv:2108.06254, An Operational Environment for Quantum Self-Testing](https://arxiv.org/pdf/2108.06254)
