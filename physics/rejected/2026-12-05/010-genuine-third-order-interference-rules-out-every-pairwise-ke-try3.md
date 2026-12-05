# Genuine third-order interference rules out every pairwise-kernel probability rule

- Hypothesis: #10 Genuine third-order interference ([file](../../hypotheses/010-genuine-third-order-interference.md), [Lean](../../formal/H010.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [010-genuine-third-order-interference-rules-out-every-pairwise-ke-try3.lean](010-genuine-third-order-interference-rules-out-every-pairwise-ke-try3.lean)

## Result
Suppose a multi-path experiment shows genuine third-order interference. Then no real kernel `D(i, j, o)` exists such that, for every set S of open slits and every detector outcome o,

  prob(S, o) = Σ_{i∈S} Σ_{j∈S} D(i, j, o).

This rules out more than the pure-state Born rule `|Σ ψ_i|²`. The same form also covers:
- density matrices and any mixture of pure states;
- decoherence functionals of quantum measure theory;
- real, complex and quaternionic quantum mechanics, since each gives a real kernel `Re(ψ_i conj ψ_j)` or `Re ρ_ij`;
- classical stochastic paths (a diagonal kernel);
- non-positive, non-symmetric "quasi-kernels" that no physical theory would allow.

So a single nonzero third-order term means the data cannot be described by any rule in which probability depends on paths only two at a time, no matter what hidden states, noise or mixing are allowed.

## How it follows from the hypothesis
1. Define the cross sum `pairSum D X Y o = Σ_{i∈X} Σ_{j∈Y} D(i,j,o)`. A kernel rule gives `prob(S,o) = pairSum D S S o`.
2. `pairSum` splits over disjoint unions in its first slot (`Finset.sum_union`). It also splits in its second slot, by splitting each inner sum and recombining with `Finset.sum_add_distrib`.
3. For pairwise disjoint A, B, C, the sets A∪B and C are also disjoint. So each of the seven terms of I3 expands into the nine cross sums `pairSum X Y` with X, Y ∈ {A, B, C}.
4. Count the terms. The triple union contributes every ordered pair once. Each pair-union removes its own four, and the single sets add back the diagonal terms. Every coefficient comes to 0, so a kernel rule forces `I3 = 0` on every disjoint triple.
5. The hypothesis gives a disjoint triple with `I3 ≠ 0`. If a kernel D reproduced the data, substituting it into that I3 would give 0. That is a contradiction, so no such kernel exists.

## Why the hypothesis is needed
Without genuine third-order interference, the Result can fail. In the world `w0` where nothing is ever detected, the zero kernel reproduces every rate exactly, so a kernel description exists. The proof of the Result uses only the nonzero third-order term. No other property of a World (nonnegativity, blocking, subnormalisation) plays any role.

```lean
/-- Probability rule given by a two-path kernel `D`: the rate for open set `S` at outcome
`o` is the double sum of `D i j o` over ordered pairs of open paths. Born rule, density
matrices, decoherence functionals and classical path mixtures all have this form. -/
def kernelProb {n m : ℕ} (D : Fin n → Fin n → Fin m → ℝ) (S : Finset (Fin n)) (o : Fin m) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S, D i j o

/-- No two-path kernel, of any kind, reproduces the detection statistics of the world. -/
def Result (w : World) : Prop :=
  ¬ ∃ D : Fin w.nPaths → Fin w.nPaths → Fin w.nOut → ℝ,
      ∀ S o, w.prob S o = kernelProb D S o
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**Match.** `Result` says that no real kernel `D : Fin n → Fin n → Fin m → ℝ` gives `prob S o = Σ_{i,j∈S} D i j o` for every S and o. The English says the same, and its list of things covered (pure-state Born rule, density matrices, decoherence functionals, real/complex/quaternionic quantum mechanics through `Re`, classical diagonal kernels, quasi-kernels) is all inside "arbitrary real D". The phrase "no matter what hidden states, noise or mixing" goes a little far: it holds only for mixing that is linear in D, which is still a kernel. I'll still call it a match, because an arbitrary D absorbs any linear mixture.

**From the wild part.** No. The Result is just the contrapositive of the result that defines Sorkin's hierarchy. In Sorkin 1994, a "level-2" or "quantal" measure is one with I₃ = 0. It is equivalent to μ(S) = D(S,S) for a bi-additive decoherence functional, which on a finite path set is exactly `Σ_{i,j∈S} D(i,j)`. The proof is the standard inclusion–exclusion count. Steps 1–4 are textbook facts about bilinear forms, and step 5 is "I₃ ≠ 0 contradicts I₃ = 0". The hypothesis is only used as a witness to plug into that contrapositive, so the Result adds nothing about the physics. It also needs none of the `World` structure, as the authors admit. The "Why the hypothesis is needed" section uses the zero world `w0`, which is trivial and shows nothing beyond the fact that the implication is not vacuous. The `sat` witness `w3` is a made-up toy world that only clicks when all three slits are open, not a physical model.

**Novelty.** This is a known result. Sorkin's original paper (gr-qc/9401003) defines the hierarchy by I_{k+1} = 0 and gives quantum theory as the level-2 case, with μ(X) = D(X;X). Later work treats "no third-order interference" as the defining property of quadratic/decoherence-functional theories (Ududec–Barnum–Emerson; Dakić–Paterek–Brukner "Density cubes", 1308.2822). The three-slit experiments (1007.4193) are motivated by exactly the logic "I₃ ≠ 0 ⇒ not Born/quadratic".

Verdict: don't keep it. It is a correct but trivial contrapositive of a 1994 definition-level theorem.

Search: "Sorkin quantum measure theory third-order interference vanishes decoherence functional quadratic measure I3 = 0" (standard mode).

Sources:
- [Sorkin, gr-qc/9401003](https://arxiv.org/abs/gr-qc/9401003)
- [Sinha et al., 1007.4193](https://arxiv.org/abs/1007.4193)
- [Three-slit experiments and quantum nonlocality, 1104.0091](https://arxiv.org/pdf/1104.0091)
- [Third-order interference and …, 1103.0638](https://ar5iv.arxiv.org/html/1103.0638)
- [Ududec, Barnum, Emerson, 0909.4787](https://www.math.uwaterloo.ca/~jemerson/papers/0909.4787v1.pdf)
- [Density cubes and higher-order interference theories, 1308.2822](https://arxiv.org/pdf/1308.2822)
- [Violation of no signaling in higher order quantum measure theories, 1308.6065](https://arxiv.org/pdf/1308.6065)
- [A Generalized Quantum Theory, 1402.0159](https://arxiv.org/pdf/1402.0159)
