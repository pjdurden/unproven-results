# Superdeterministic hidden variables and initial data cannot be almost surely constant

- Hypothesis: #2 Superdeterminism ([file](../../hypotheses/002-superdeterminism.md), [Lean](../../formal/H002.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [002-superdeterministic-hidden-variables-and-initial-data-cannot-try1.lean](002-superdeterministic-hidden-variables-and-initial-data-cannot-try1.lean)

## Result
In any world described by the hypothesis, there is a Bell test with two properties:

1. Its hidden variable is genuinely random. No real number `c` has `λ = c` almost surely over the ensemble of histories.
2. The initial data of the universe is also genuinely random. No real number `c` has `init = c` almost surely.

So superdeterminism cannot work with one sharp, fine-tuned cosmic initial condition and a fixed hidden state. The initial data has to vary across the ensemble. It must also be correlated with the settings in a way that a constant could never be.

## How it follows from the hypothesis
1. The hypothesis gives a test `e` that violates the CHSH inequality. Because the hypothesis covers every test, `e` is also setting dependent, and its hidden variable is fixed by the initial data: `λ = h ∘ init` almost surely, for some measurable `h`.
2. (`lam_not_const`) Suppose `λ = c` almost surely. Take any measurable set `s` and any settings `i, j`. Then the event `{λ ∈ s, a = i, b = j}` equals `{c ∈ s, a = i, b = j}` almost surely, and the event `{λ ∈ s}` equals `{c ∈ s}` almost surely. So their probabilities are equal.
3. Split into two cases. If `c ∈ s`, the first event becomes `{a = i, b = j}` and the second becomes the whole space, which has probability 1 because the ensemble is a probability measure. If `c ∉ s`, both events are empty. In both cases the product formula of setting independence holds. That contradicts setting dependence, so `λ` is not almost surely constant.
4. Suppose `init = c` almost surely. Combining this with `λ = h(init)` almost surely gives `λ = h(c)` almost surely, which contradicts step 3.

## Why the hypothesis is needed
Take the model world `mkWorld (fun _ => 0)`. It is the same finite ensemble, but its hidden variable is identically `0`. In that world the Result fails, because `λ = 0` everywhere. The Result is therefore not a tautology about Bell tests.

What forces `λ` to vary is the hypothesis's claim that settings are never independent of the hidden variable. A constant variable is independent of everything. The hypothesis also says `λ` is a function of the initial data, and that carries the randomness back to the initial data.

```lean
open MeasureTheory

/-- In some Bell test, neither the hidden variable nor the initial data of the universe is
almost surely constant over the ensemble of histories. -/
def Result (w : World) : Prop :=
  ∃ e : w.Exp,
    (¬ ∃ c : ℝ, ∀ᵐ ω ∂w.μ, (w.test e).lam ω = c) ∧
    (¬ ∃ c : ℝ, ∀ᵐ ω ∂w.μ, w.init ω = c)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The Lean `Result` says only this: some test `e` has `λ` not almost-surely constant and `init` not almost-surely constant, with respect to the ensemble measure `w.μ`. The English goes further in three ways.
  - It says init "must also be correlated with the settings in a way a constant could never be". `Result` says nothing about how init is correlated with the settings.
  - It says superdeterminism "cannot work with one sharp, fine-tuned cosmic initial condition". That is a claim about the physics. What the theorem actually shows is narrower: init is not degenerate under the chosen ensemble measure over histories. A single actual universe with one sharp initial condition, where the statistics are frequencies inside that universe, is not addressed. The non-constancy comes from how the model is set up (ensemble = probability measure over histories), not from physics.
  - It calls the hidden variable and init "genuinely random". All the theorem gives is "not a.s. constant".
- **FROM_WILD.** The proof is: a constant random variable is independent of every other random variable. Add `λ = h∘init` and init can't be constant either. It does use the `¬SettingIndependent` clause, but only by reading that clause back. Saying "the settings are correlated with λ" already means λ is not degenerate. The `init` half then follows immediately from the `FixedByInitialData` assumption in the model. None of the specifically superdeterministic content does any work: local determinism, quantum statistics, and the Bell violation play no role in the argument. The countermodel `mkWorld (fun _ => 0)` only shows that the hypothesis isn't vacuous. It doesn't make the result substantive.
- **NOVELTY.** That a degenerate variable is independent of everything is textbook probability. The superdeterminism literature defines measurement dependence as ρ(λ|a,b) ≠ ρ(λ) and takes non-trivial variation of λ and initial data across the ensemble for granted. It also already discusses the fine-tuned-initial-condition objection directly. My one search found nothing stating this exact lemma, but it's a standard fact, so I'm classing it as KNOWN rather than new.
- **Verdict:** not worth keeping. Hostile summary: "measurement dependence implies the variable isn't constant", an overreaching English gloss included.
- Search: "measurement independence constant hidden variable trivially independent superdeterminism initial conditions ensemble". Sources:
  - [arXiv 2509.23047](https://arxiv.org/html/2509.23047v1)
  - [PhilSci: Statistical independence and superdeterminism](https://philsci-archive.pitt.edu/26764/1/Statistical_independence_and_superdeterminism.pdf)
  - [arXiv 2604.00311](https://arxiv.org/html/2604.00311v1)
  - [arXiv 2003.11989](https://arxiv.org/pdf/2003.11989v3)
  - [arXiv 2308.11262](https://arxiv.org/pdf/2308.11262)
  - [ORA Oxford](https://ora.ox.ac.uk/objects/uuid:95fdf72b-168f-49dc-a1d2-7fec5cf51535/files/swp988k11m)
