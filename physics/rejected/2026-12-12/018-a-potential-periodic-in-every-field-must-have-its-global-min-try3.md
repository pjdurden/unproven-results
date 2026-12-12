# A potential periodic in every field must have its global minimum at nonpositive energy

- Hypothesis: #18 Stable dark energy is forbidden ([file](../../hypotheses/018-stable-dark-energy-is-forbidden.md), [Lean](../../formal/H018.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [018-a-potential-periodic-in-every-field-must-have-its-global-min-try3.lean](018-a-potential-periodic-in-every-field-must-have-its-global-min-try3.lean)

## Result
Take a World whose scalar potential is periodic in every field direction. This is the case for axions, whose field space is a torus. Field units are chosen so that every period equals 1, which means V(p + k) = V(p) for every integer vector k. Then V has a global minimum p. That minimum is a critical point (∇V(p) = 0) and its vacuum energy satisfies V(p) ≤ 0.

So you cannot build a quantum-gravity-compatible periodic potential that is positive everywhere. This rules out, for example, V = Λ⁴(1 − cos φ) + V₀ with V₀ > 0, and its multi-field versions. Lifting an axion landscape by any positive constant is forbidden. Every axion-type potential must reach Minkowski or anti-de Sitter energy somewhere. Without the hypothesis, the result fails.

## How it follows from the hypothesis
1. The unit box K = [0,1]ⁿ in field space is compact and nonempty, and V is continuous because it is C². By the extreme value theorem, V restricted to K reaches its minimum at some p ∈ K.
2. Take any field value q. Split it componentwise as q = r + ⌊q⌋, where r = frac(q) lies in K and ⌊q⌋ is an integer vector. Periodicity gives V(q) = V(r), and Step 1 gives V(r) ≥ V(p). So p is a global minimum of V on all of field space.
3. A global minimum is a local minimum. By Fermat's theorem, the derivative of V vanishes at p.
4. Suppose V(p) > 0. Then p would be a local minimum with positive vacuum energy, which is a metastable de Sitter vacuum. The hypothesis forbids that, so V(p) ≤ 0.

## Why the hypothesis is needed
Take the World with no moduli (n = 0) and constant potential V ≡ 3, Mpl = 1 and H ≡ 1. This is a pure cosmological constant. It satisfies the Klein–Gordon equations and the Friedmann constraint. Its potential is trivially periodic, yet its only vacuum has energy 3 > 0. So the Result fails in this World. Its only vacuum is exactly the stable de Sitter point the hypothesis forbids.

```lean
/-- The potential is periodic with unit period in every field direction
(axion-like moduli on a torus, fields measured in units of their periods). -/
def AxionPeriodic (w : World) : Prop :=
  ∀ (p : Fin w.n → ℝ) (k : Fin w.n → ℤ), w.V (p + fun i => (k i : ℝ)) = w.V p

/-- Every periodic potential has a global minimum, which is a critical point
with nonpositive vacuum energy. -/
def Result (w : World) : Prop :=
  AxionPeriodic w →
    ∃ p : Fin w.n → ℝ, (∀ q, w.V p ≤ w.V q) ∧ fderiv ℝ w.V p = 0 ∧ w.V p ≤ 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English says a potential periodic in every field has a global minimum that is a critical point with V ≤ 0. That is exactly what Result says. The extra lines ("rules out Λ⁴(1−cos φ)+V₀ with V₀>0", "every axion potential must reach Minkowski or AdS somewhere") just restate the same thing with an example. Two caveats. First, the n = 0 counterexample only works because "periodic" means nothing when there are zero fields, so "without the hypothesis the result fails" is shown only in that degenerate case. Second, nothing in the formal World is tied to quantum gravity. Neither makes the claim larger than Result, so MATCH: YES.
- **From the wild part.** No, the hypothesis is only applied directly once. Steps 1–3 are standard mathematics: a continuous periodic function reaches its minimum on the compact unit box, periodicity makes that a global minimum, and Fermat's theorem makes it a critical point. They never use the hypothesis or the KG/Friedmann fields. Step 4 takes "no local minimum has V > 0" and applies it to one particular local minimum. So Result is the hypothesis plus "periodic continuous functions have minima", a special case of the hypothesis on a class of potentials. Nothing about dark energy or rolling is involved. The surprising-sounding conclusion ("you can't lift an axion landscape by a positive constant") is just "no dS minima" said again.
- **Novelty.** That the dS conjecture conflicts with periodic axion potentials, and forbids a positive constant added to them, is well covered in the swampland literature. For example, Emelin–Tatar discuss periodic axion potentials against the gradient criterion, there is work on axion hilltops and the refined criterion, and the review notes that the conjecture's immediate consequence is no dS vacua. I didn't find a paper that states this exact corollary, presumably because it is too immediate to write down. I count it as KNOWN because it follows at once from the stated conjecture.
- **Verdict: not worth keeping.** It is a trivial corollary of the hypothesis, and the hypothesis does no physical work in it.

Sources:
- [arXiv:1811.07378 Axion Hilltops, Kähler Modulus Quintessence and the Swampland Criteria](https://arxiv.org/abs/1811.07378)
- [arXiv:1811.05463 Racetrack Potentials and the de Sitter Swampland Conjectures](https://arxiv.org/pdf/1811.05463)
- [arXiv:1809.00478](https://pdf.arxiv.org/pdf/1809.00478)
- [JHEP12(2018)032](https://link.springer.com/content/pdf/10.1007/JHEP12(2018)032.pdf)
- [arXiv:1903.06239 The Swampland: Introduction and Review](https://arxiv.org/pdf/1903.06239)
- [PMC7889581](https://pmc.ncbi.nlm.nih.gov/articles/PMC7889581)
