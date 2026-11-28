# Third-order interference keeps the detection statistics a fixed distance away from every Born-rule model

- Hypothesis: #10 Genuine third-order interference ([file](../../hypotheses/010-genuine-third-order-interference.md), [Lean](../../formal/H010.lean))
- Date: 2026-11-28
- Status: REJECTED
- Lean: [010-third-order-interference-keeps-the-detection-statistics-a-fi-try3.lean](010-third-order-interference-keeps-the-detection-statistics-a-fi-try3.lean)

## Result
Take a multi-slit world with genuine third-order interference. Then there is one fixed tolerance ε > 0 with the following property. Pick any squared-amplitude (Born-rule) model. Its amplitudes ψ(i, o), for each slit i and pixel o, may take values in any real inner product space V. The model's prediction for slit configuration S at pixel o is ‖Σ_{i∈S} ψ(i, o)‖². Then at least one configuration S and one pixel o has a predicted probability that differs from the observed one by at least ε.

V can have any dimension. This covers real, complex and quaternionic amplitudes, since each is a real inner product space once you forget the scalars. It also covers internal degrees of freedom, and mixed states written as vectors on a larger space. ε does not depend on the model, so no sequence of Born-rule models of any size can get arbitrarily close to the data. In particular, fitting a larger or more detailed quantum model cannot remove the deviation. One explicit choice is ε = |I3|/8, where I3 is the observed third-order term.

## How it follows from the hypothesis
1. **Born rule cancels third order (`born_I3`).** In any real inner product space, ‖a+b+c‖² − ‖a+b‖² − ‖b+c‖² − ‖a+c‖² + ‖a‖² + ‖b‖² + ‖c‖² = 0. To see this, expand each square with ‖x+y‖² = ‖x‖² + 2⟨x,y⟩ + ‖y‖² and split ⟨a+b, c⟩ by linearity. Every term then cancels.
2. **Sums split over disjoint sets.** For mutually disjoint slit sets A, B, C, the amplitude summed over A∪B∪C is the sum of the three separate amplitudes. The same holds for each union of two. So any Born model gives exactly zero for Sorkin's I3 on A, B, C at every pixel.
3. **Fix the tolerance.** The hypothesis gives disjoint A, B, C and a pixel o with I3 ≠ 0. Set ε = |I3|/8, which is positive.
4. **Argue by contradiction.** Suppose some Born model matches all seven probabilities in I3 to within ε. The observed I3 equals the model's I3, which is 0 by step 2, plus a signed sum of seven errors. Each error is smaller than ε, so |I3| < 7ε = 7|I3|/8. That is impossible because |I3| > 0.

## Why the hypothesis is needed
Without third-order interference the Result can fail. In the world `w0`, no particle is ever detected. The zero amplitude ψ = 0 reproduces it exactly, so no positive ε works. More generally, every genuine quantum world is a Born model with zero error, so the Result fails there too.

The Result is strictly weaker than the hypothesis, so it is not a restatement. Take a two-slit world with p({0}) = p({1}) = 0 and p({0,1}) = 1. It has no third-order term at all, because it has only two slits. Yet it is also robustly non-Born: if ‖a‖ = ‖b‖ = 0 then ‖a+b‖ = 0.

```lean
/-- The statistics stay a uniform distance `ε` from every squared-amplitude
(Born-rule) model, with amplitudes in any real inner product space. -/
def Result (w : World) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧
    ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      (ψ : Fin w.nPaths → Fin w.nOut → V),
      ∃ (S : Finset (Fin w.nPaths)) (o : Fin w.nOut),
        ε ≤ |w.prob S o - ‖∑ i ∈ S, ψ i o‖ ^ 2|
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English says what `Result` says. `Result` asks for one ε > 0 that works against every family of amplitudes ψ : paths × outcomes → V, where V is any real inner product space. For each such family, some configuration S and pixel o must be off by at least ε, measured against ‖Σ_{i∈S} ψ i o‖². Complex and quaternionic amplitudes are covered: you view them as real inner product spaces using the real part of the inner product, and the norm stays the same. "No sequence of Born models gets arbitrarily close" is just ∃ε ∀ψ said another way. ε = |I3|/8 is offered only as one possible witness, not as part of the claim. The two-slit remark about "strictly weaker" is side commentary that the Result does not depend on. I see no overclaim. One small caveat: `V : Type` is limited to universe 0, which doesn't matter physically.
- **FROM_WILD: NO.** The whole argument is Sorkin's own starting point: a quadratic measure satisfies I3 = 0. Here that is the identity in step 1, which holds in any real inner product space after expanding the squares. The "fixed distance" part adds only one step. I3 is a linear combination of seven probabilities with coefficients ±1, so if every probability is within ε of the model's, the observed I3 is within 7ε of the model's I3, which is 0. The hypothesis is used only to supply a nonzero number |I3|. The conclusion amounts to "I3 ≠ 0, so the data are not Born, and robustly so," which is the definition of the hypothesis plus the triangle inequality. Nothing depends on the physics of post-quantum measure theory. You could call it a restatement with a margin built in.
- **NOVELTY: KNOWN.** Sorkin (1994, gr-qc/9401003) shows that any quadratic (Born) measure has I3 = 0. Experimental three-slit tests (Sinha et al. 2010, arXiv:1007.4193) rest on the same contrapositive: a nonzero measured I3, after accounting for error bars, means a deviation from Born. The robust version with an explicit ε is the error-propagation reasoning those experiments already use. My search turned up the standard material: Born/Hilbert-space linearity forces I3 = 0, and there is a characterization of theories with no third-order interference. It did not turn up any paper on the real or quaternionic cases specifically. Those cases need nothing new, since step 1 holds in any real inner product space.

Sources:
- [Sorkin, Quantum mechanics as quantum measure theory (gr-qc/9401003)](https://arxiv.org/abs/gr-qc/9401003)
- [Sinha et al., three-slit test (1007.4193)](https://arxiv.org/abs/1007.4193)
- [Three-slit experiments and quantum nonlocality (1104.0091)](https://arxiv.org/pdf/1104.0091)
- [Jordan algebras / no third-order interference (1103.0638)](https://www.arxiv.org/pdf/1103.0638)
- [Barnum–Emerson–Ududec higher-order interference (Waterloo PDF)](https://www.math.uwaterloo.ca/~jemerson/papers/0909.4787v1.pdf)
- [Violation of no signaling in higher order quantum measure theories (1308.6065)](https://arxiv.org/pdf/1308.6065)
- [Sensitive single-photon test of extended quantum theory (2103.17209)](https://arxiv.org/pdf/2103.17209)
