# A periodic multi-axion potential has its global minimum at zero or negative energy

- Hypothesis: #18 Stable dark energy is forbidden ([file](../../hypotheses/018-stable-dark-energy-is-forbidden.md), [Lean](../../formal/H018.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [018-a-periodic-multi-axion-potential-has-its-global-minimum-at-z-try2.lean](018-a-periodic-multi-axion-potential-has-its-global-minimum-at-z-try2.lean)

## Result
Take a World whose potential is periodic on field space. This means shifting any combination of fields by integer multiples of a common period L > 0 leaves V unchanged, as for a potential of axions living on a torus. Then V has a global minimum, and the vacuum energy there is at most zero. The true ground state of any pure-axion sector is therefore Minkowski or anti-de Sitter, never de Sitter.

So a natural-looking axion quintessence or axion landscape potential such as V = Λ + Σ Aⱼ(1 − cos(...)) with Λ > 0 is ruled out. More generally, no strictly positive periodic potential is allowed. The bound applies to the lowest value V reaches over the whole of field space, which is a global statement. The hypothesis is only local: it forbids positive local minima.

## How it follows from the hypothesis
1. **Reduction into a box.** For each field value x and period L > 0, the shift x − L⌊x/L⌋ lies in [0, L]. This uses ⌊x/L⌋ ≤ x/L < ⌊x/L⌋ + 1, multiplied through by L > 0 (`reduce_mem`).
2. **Compactness.** The box [0, L]ⁿ is compact and nonempty, and V is continuous because it is C². So V restricted to the box attains its minimum at some point p.
3. **The box minimum is global.** Take any field point x. Shift every coordinate by the integer multiple from step 1. By periodicity V(x) equals V at a point of the box, and that value is at least V(p). So V(p) ≤ V(x) for every x.
4. **A global minimum is a local minimum.** Since V(p) ≤ V(x) everywhere, p is in particular a local minimum of V.
5. **Apply the hypothesis.** If V(p) > 0, then p would be a metastable de Sitter vacuum, which the hypothesis forbids. So V(p) ≤ 0.

## Why the hypothesis is needed
Steps 1 to 4 hold in any World with a periodic potential. They only produce a global minimum p, with no information about its sign. The sign comes only from step 5. Without the hypothesis, a constant positive potential V ≡ 3 is a valid World: it is periodic, it sits in exact de Sitter with H = 1 and Mpl = 1, and its minimum value is 3 > 0. The `needs` theorem builds exactly this World and shows that Result fails for it.

```lean
/-- The potential is periodic on field space with a common period `L > 0`: it is invariant
under shifting the fields by any integer multiple of `L` in every direction (a multi-axion
potential on a torus). -/
def AxionPeriodic (w : World) : Prop :=
  ∃ L : ℝ, 0 < L ∧ ∀ (x : Fin w.n → ℝ) (k : Fin w.n → ℤ),
    w.V (fun i => x i + L * (k i : ℝ)) = w.V x

/-- A periodic potential has a global minimum, and its vacuum energy there is non-positive
(the true vacuum is Minkowski or anti-de Sitter). -/
def Result (w : World) : Prop :=
  AxionPeriodic w → ∃ p : Fin w.n → ℝ, (∀ x, w.V p ≤ w.V x) ∧ w.V p ≤ 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**Match.** The English claim says the same thing as `Result`: if V is periodic, V has a global minimum p, and V(p) ≤ 0. The extra lines ("no strictly positive periodic potential," "Λ + Σ Aⱼ(1 − cos) with Λ > 0 is ruled out") follow directly from it. Two small stretches:
- "The true ground state of any pure-axion sector is Minkowski or AdS" adds physics that the Lean doesn't model. It is only a statement about where V is lowest, not about vacuum selection.
- The `needs` theorem is cited but not shown. Its counterexample (V ≡ 3) is the same World as `notAlways`, so the claim is believable.

**Not from the wild part.** This is a special case of the hypothesis, not a consequence of it.
- Steps 1–4 are standard maths: a continuous periodic function attains its minimum on a compact fundamental domain, and a global minimum is a local minimum.
- The hypothesis then enters exactly once, applied to that single point p. It says "no local minimum has V > 0", and the result says "this particular local minimum has V ≤ 0". That is the hypothesis applied to one point.
- Nothing physical is used. The KG equations, the Friedmann constraint, Mpl and the rolling trajectory all go unused, so the "must roll / dark energy evolves" content plays no part.
- The "needs" argument only shows the hypothesis isn't redundant. It doesn't show anything non-trivial is derived from it.
- The Lean `Hypothesis` is also much weaker than the actual OOSV conjecture. OOSV requires |∇V| ≥ c·V/Mpl, which rules out any point with V > 0 and ∇V = 0, not only minima. The original conjecture would forbid positive cosine maxima too. The result therefore captures only the "no positive local minima" part.

**Novelty.** That cosine/axion potentials with a positive offset conflict with the de Sitter swampland conjecture is already in the literature:
- The original conjecture rules out V > 0 with ∇V = 0.
- Papers note that the standard axion-quintessence potential is "problematic in the original version" of the conjecture but compatible with the refined one (e.g. arXiv:1811.04664 and related quintessence-axion swampland papers).
- The step "a periodic potential's global minimum is a local minimum" is textbook.

**Verdict:** not worth keeping. It is correct, but it is a one-line instantiation of a weakened form of the hypothesis, wrapped in a compactness argument.

Sources:
- [arXiv:1809.00478](https://ar5iv.arxiv.org/html/1809.00478)
- [arXiv:1811.04664](https://arxiv.org/pdf/1811.04664v1)
- [arXiv:1808.08967](https://arxiv.org/pdf/1808.08967.pdf)
- [JHEP12(2018)032](https://link.springer.com/content/pdf/10.1007/JHEP12(2018)032.pdf)
- [The Swampland: Introduction and Review, arXiv:1903.06239](https://arxiv.org/pdf/1903.06239)
