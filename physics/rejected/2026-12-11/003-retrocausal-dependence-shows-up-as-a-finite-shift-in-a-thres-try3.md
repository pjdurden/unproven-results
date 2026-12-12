# Retrocausal dependence shows up as a finite shift in a threshold probability

- Hypothesis: #3 Retrocausality ([file](../../hypotheses/003-retrocausality.md), [Lean](../../formal/H003.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [003-retrocausal-dependence-shows-up-as-a-finite-shift-in-a-thres-try3.lean](003-retrocausal-dependence-shows-up-as-a-finite-shift-in-a-thres-try3.lean)

## Result
Suppose a hidden-state model of a two-wing quantum experiment is retrocausal. Then one wing has two settings with this property: there is a **rational** cutoff `q` and a **fixed margin** `1/(n+1)` such that switching that wing's future setting changes the probability that the hidden variable is at most `q` by more than `1/(n+1)`. The other setting and the whole past are held fixed. This happens on a set of pasts with positive probability.

The hypothesis only says that some law of the hidden state changes. In principle that change could be spread over uncountably many events and be arbitrarily small at each one. The result says this cannot happen. The change must appear as a shift of definite size in one countable, explicit statistic: a single threshold event "λ ≤ q". So the backward-in-time dependence is a bias of definite size in one yes/no question about the hidden variable.

## How it follows from the hypothesis
1. The hypothesis gives two setting pairs whose hidden-state kernels `K` and `L` differ on a non-null set of pasts. Both kernels are Markov, so every `K o` and `L o` is a probability measure.
2. Suppose the result fails. Then for every rational `q` and every `n`, at almost every past, `|K o (Iic q) - L o (Iic q)| ≤ 1/(n+1)`.
3. There are only countably many pairs `(q, n)`, so `ae_all_iff` (used twice) gives one full-measure set of pasts where all of these bounds hold together.
4. At such a past, the gap at each rational `q` is at most `1/(n+1)` for every `n`. By the Archimedean property (`exists_nat_one_div_lt`) the gap is zero. So `K o` and `L o` agree on every half-line `(-∞, q]` with `q` rational.
5. These half-lines form a π-system that generates the Borel σ-algebra of ℝ (`isPiSystem_Iic_rat`, `borel_eq_generateFrom_Iic_rat`). Both measures have total mass 1, so they are equal (`ext_of_generate_finite`).
6. So `K o = L o` almost surely, which contradicts step 1. The same argument covers the B wing.

## Why the hypothesis is needed
Take the world from `notAlways`, where the hidden-state law ignores the settings. Every threshold gap is then exactly 0, which is never more than `1/(n+1)`. So the Result fails (`needs`). Without retrocausal dependence, nothing forces such a shift.

```lean
open MeasureTheory ProbabilityTheory

/-- Two laws of the hidden state given the past differ by a definite margin at a single
threshold: for some rational `q` and some `n`, the chance that the hidden variable is at most
`q` differs by more than `1/(n+1)` on a set of pasts of positive probability. -/
def ThresholdShift (μ : Measure ℝ) (K L : Kernel ℝ ℝ) : Prop :=
  ∃ (q : ℚ) (n : ℕ), ¬ ∀ᵐ o ∂μ,
    |(K o (Set.Iic (q : ℝ))).toReal - (L o (Set.Iic (q : ℝ))).toReal| ≤ 1 / ((n : ℝ) + 1)

/-- Changing one wing's setting, with the past and the other setting fixed, shifts some
rational threshold probability of the hidden variable by a definite margin. -/
def Result (w : World) : Prop :=
  (∃ (a a' : Fin w.sA) (b : Fin w.sB),
      ThresholdShift w.past (w.hidden a b) (w.hidden a' b)) ∨
  (∃ (a : Fin w.sA) (b b' : Fin w.sB),
      ThresholdShift w.past (w.hidden a b) (w.hidden a b'))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English describes Result correctly: a rational cutoff q, a margin 1/(n+1), a set of pasts with positive probability, and either wing. Lines like "the backward-in-time dependence is a bias of definite size" are framing, not extra content.
- **FROM_WILD: NO.** Result is just Hypothesis restated. It uses nothing about the future, Bell, spacelike separation, the Born rule or `agrees`. The only fact used is that each `hidden a b` is a Markov kernel indexed by settings. For any two probability kernels K and L and any measure μ, these two statements are equivalent:
  - K o ≠ L o on a set of pasts with positive probability;
  - some rational-threshold CDF gap exceeds some 1/(n+1) on a set with positive probability.

  The proof's steps (ae_all_iff over a countable index, the Archimedean property, the π-system of rational half-lines, uniqueness of finite measures) show it is plain measure theory. The converse is trivial: a threshold shift means the laws differ. So Hypothesis ⇔ Result for every World. The claim in the English that a change "could in principle be spread over uncountably many events and be arbitrarily small" is a straw man: a CDF determines a probability measure on ℝ. The "Why the hypothesis is needed" section only shows that the trivial converse direction is not vacuous. Nothing here is physics, and nothing is specific to retrocausality: the same result holds for any setting-indexed kernel. Price's model (arXiv:1002.0906) is never engaged.
- **NOVELTY: KNOWN.** This is the textbook fact that a CDF on the rationals determines a distribution, i.e. π-λ uniqueness. I searched "probability measures on R equal if they agree on (-inf,q] for rational q pi-system uniqueness". No source stated the rational-threshold version word for word, but sources confirm the general rule: probability measures that agree on a generating π-system are equal. Mathlib has it as `borel_eq_generateFrom_Iic_rat` plus `ext_of_generate_finite`.
- **Verdict:** discard. It is a correct measure-theory lemma with physics vocabulary on top.

Sources:
- [Pi-system (Wikipedia)](https://en.wikipedia.org/wiki/Pi-system)
- [MA40042 Measure Theory notes](https://mpaldridge.github.io/assets/pdf/ma40042-notes-08.pdf)
- [π-λ Theorem notes](https://jjdavidson.github.io/notes/measure-theory/pi-lambda.html)
- [Probability Tidbits 3 – Pi Systems](https://oneraynyday.github.io/math/2022/08/23/Pi-Systems)
