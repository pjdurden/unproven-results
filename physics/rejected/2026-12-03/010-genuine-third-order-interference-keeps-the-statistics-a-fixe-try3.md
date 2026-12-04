# Genuine third-order interference keeps the statistics a fixed distance from every Born-rule model, in any dimension

- Hypothesis: #10 Genuine third-order interference ([file](../../hypotheses/010-genuine-third-order-interference.md), [Lean](../../formal/H010.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [010-genuine-third-order-interference-keeps-the-statistics-a-fixe-try3.lean](010-genuine-third-order-interference-keeps-the-statistics-a-fixe-try3.lean)

## Result

Suppose a world shows genuine third-order interference. Then there is one fixed tolerance ε > 0 that separates it from every quantum model of the experiment.

A quantum model here gives each path i and detector pixel o an amplitude ψ i o. That amplitude is a vector in ℂ^d, and the dimension d is arbitrary, so the paths may carry polarization, spin or other internal degrees of freedom. The model predicts that the probability of a click at o with slit set S open is the Born rule ‖∑_{i∈S} ψ i o‖².

The result is that for every d and every choice of amplitudes, at least one configuration S and pixel o has an observed probability that differs from the model's prediction by at least ε. The same ε works for all models.

This rules out more than an exact quantum description. No sequence of quantum models, even with growing internal dimension, can reproduce the statistics in the limit. The gap is uniform, so an experiment with enough precision can certify it. The proof gives ε = |I3|/7, where I3 is the observed third-order term.

## How it follows from the hypothesis

1. **Born models have no third-order interference (`born_I3`).** For any vectors a, b, c in ℂ^d, expanding the squared norms gives:
   ‖a+b+c‖² − ‖a+b‖² − ‖b+c‖² − ‖a+c‖² + ‖a‖² + ‖b‖² + ‖c‖² = 0.
   This uses ‖x+y‖² = ‖x‖² + 2 Re⟨x,y⟩ + ‖y‖² and the fact that the inner product is additive in its first argument.
2. **Disjoint slit sets add their amplitudes (`sum_born_I3`).** If A, B and C are pairwise disjoint, the amplitude sum over A ∪ B splits as the sum over A plus the sum over B, and the same holds for the other unions. So for every Born model, its I3 on disjoint sets is exactly 0.
3. **Pick the gap from the hypothesis (`main`).** The hypothesis gives disjoint A, B, C and a pixel o where I3 = t ≠ 0. Set ε = |t|/7, which is positive.
4. **Argue by contradiction.** Suppose some Born model matches all seven configurations A∪B∪C, A∪B, B∪C, A∪C, A, B, C at pixel o to within less than ε. I3 is a signed sum of these seven probabilities with coefficients ±1. By step 2 the model's own signed sum is 0. So t equals the signed sum of seven errors, each smaller than |t|/7 in size. That gives |t| < |t|, which is impossible.

## Why the hypothesis is needed

In the world w0, nothing is ever detected. The amplitudes ψ = 0 reproduce it exactly, so every error is 0 and no positive ε can work. Therefore `Result w0` fails (`needs`).

The hypothesis is what drives the proof. The only thing that blocks quantum models is a nonzero third-order term, because step 2 shows every Born model, in every dimension, has I3 = 0. The size of that term sets the size of the gap.

The converse does not hold. For example, take a two-path world with P({0}) = 1, P({1}) = 0 and P({0,1}) = 1/2. It has I3 = 0 on every disjoint triple, yet no Born model fits it. So the Result is a genuine consequence of the hypothesis, not a restatement of it.

```lean
/-- Born-rule prediction: each path `i` carries a vector amplitude `ψ i o` in `ℂ^d`
at pixel `o` (internal degrees of freedom allowed), and the click probability with
slits `S` open is the squared norm of the summed amplitude. -/
def bornProb {n m d : ℕ} (ψ : Fin n → Fin m → EuclideanSpace ℂ (Fin d))
    (S : Finset (Fin n)) (o : Fin m) : ℝ :=
  ‖∑ i ∈ S, ψ i o‖ ^ 2

/-- One fixed tolerance `ε > 0` separates the observed statistics from every quantum
(Born-rule) model of every internal dimension: each model misses some slit
configuration and pixel by at least `ε`. -/
def Result (w : World) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧
    ∀ (d : ℕ) (ψ : Fin w.nPaths → Fin w.nOut → EuclideanSpace ℂ (Fin d)),
      ∃ (S : Finset (Fin w.nPaths)) (o : Fin w.nOut),
        ε ≤ |w.prob S o - bornProb ψ S o|
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English describes `Result` accurately: one ε > 0 that works for every internal dimension d and every set of amplitudes ψ, with Born probability ‖∑_{i∈S} ψ i o‖². Two parts of the English go beyond the Lean statement. "An experiment with enough precision can certify it" is interpretation, not a formal claim. The two-path counterexample to the converse is a side remark that Lean does not check, though I checked it by hand and it is correct: ‖b‖² = 0 forces b = 0, so ‖a+b‖² = 1 ≠ 1/2. Neither addition inflates the formal claim, so I count this as a match.
- **FROM_WILD.** The step from Hypothesis to Result is a restatement of the defining property of Sorkin's hierarchy, not a consequence of anything wild:
  - Sorkin's own 1994 paper shows that I3 vanishes for any |∑ amplitudes|² rule, and that is exactly the content of `born_I3` / `sum_born_I3`. The vectors in ℂ^d add nothing new: the identity is polarization in any inner-product space.
  - Turning "I3 ≠ 0 ⇒ not Born" into a uniform gap ε = |I3|/7 is just the triangle inequality on seven terms. I3 is a fixed linear functional of finitely many numbers.
  - So Result is effectively "I3 ≠ 0 ⇒ the statistics are outside the closed set {I3 = 0}". The hypothesis is used only as its own negation of the known Born-rule identity, and none of the physics content is used: no post-quantum structure, no quantum measure theory. The `w0` "needs" witness only shows that the trivial world is Born-representable.
  - There is also a modelling caveat. The Born model gives each path a fixed amplitude that does not depend on which other slits are open. The literature notes that real three-slit setups with non-classical (looped) paths give I3 ≠ 0 even under standard quantum theory (arXiv:1103.0121, arXiv:2508.12940). So "I3 ≠ 0 ⇒ far from every Born model" holds only inside this idealization, which makes the physical claim weaker still.
- **NOVELTY.** This is the standard premise of every three-slit Born-rule test (Sorkin, gr-qc/9401003; Sinha et al., 1007.4193 and 0811.2068): measuring I3 ≠ 0 beyond experimental error rules out the Born rule. The explicit ε = |I3|/7 is a trivial robustness wrapper around that.
- **Verdict:** not worth keeping. It is true, but it is a definitional consequence of known mathematics and a known result.

Search: one standard search, "Sorkin third-order interference term vanishes Born rule nonzero I3 rules out quantum theory three-slit".

Sources:
- [Sorkin, gr-qc/9401003](https://arxiv.org/abs/gr-qc/9401003)
- [Sinha et al., 1007.4193](https://arxiv.org/abs/1007.4193)
- [arXiv:0811.2068](https://arxiv.org/abs/0811.2068)
- [Multi-order interference is generally nonzero](https://ar5iv.arxiv.org/html/1103.0121)
- [Interference in Quantum Mechanics](https://arxiv.org/pdf/2508.12940)
- [Third-order interference and a principle of 'quantumness'](https://arxiv.org/pdf/1103.0638)
- [Violation of no signaling in higher order quantum measure theories](https://arxiv.org/pdf/1308.6065)
- [Super quantum probabilities and three-slit experiments](https://arxiv.org/pdf/1303.3986)
- [Many-particle interference to test Born's rule](https://arxiv.org/pdf/1810.08221)
