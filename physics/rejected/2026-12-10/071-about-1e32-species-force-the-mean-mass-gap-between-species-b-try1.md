# About 1e32 species force the mean mass gap between species below 1e-27 GeV

- Hypothesis: #71 10^32 particle species weaken gravity ([file](../../hypotheses/071-10-32-particle-species-weaken-gravity.md), [Lean](../../formal/H071.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [071-about-1e32-species-force-the-mean-mass-gap-between-species-b-try1.lean](071-about-1e32-species-force-the-mean-mass-gap-between-species-b-try1.lean)

## Result
Suppose the hidden species share the energy range up to the gravity cutoff `Λ`. Then their average mass spacing is `Λ / N`. The result says this spacing is at most `10^-27` GeV, which is below `10^-18` eV. So the "hidden worlds" would form a practically continuous tower of states. Gravity would not see a few heavy sectors. It would see a quasi-continuum, packed far more densely than any energy resolution an experiment could reach.

## How it follows from the hypothesis
1. The species bound gives `Λ^2 N = M_P^2`, and the model fixes `M_P = 1.22e19` GeV.
2. The hypothesis gives `N ≥ 10^31`. Multiplying this bound by itself twice gives `N^3 ≥ 10^93`.
3. To get a contradiction, assume `Λ > N / 10^27`. Both sides are positive, so squaring keeps the inequality: `Λ^2 > N^2 / 10^54`.
4. Multiply by `N > 0` and use step 1: `M_P^2 > N^3 / 10^54`. That means `N^3 < 1.4884e38 · 10^54 < 10^93`.
5. This contradicts step 2. So `Λ ≤ N / 10^27`, which is the same as `Λ / N ≤ 10^-27`.

The key point is that the spacing scales as `M_P / N^{3/2}`. A large `N` lowers the cutoff and also divides it among more species, and these two effects together produce the 46 orders of magnitude.

## Why the hypothesis is needed
Take a world with a single species (`N = 1`). There the cutoff is the Planck mass itself, so `Λ / N = 1.22e19` GeV, which is very far above `10^-27`. The Result fails in that world. Any `N` well below about `10^31` fails in the same way.

```lean
/-- Mean mass spacing of the `N` species when they fill the range up to the
cutoff is at most `10^-27` GeV. -/
def Result (w : World) : Prop :=
  w.cutoff / (w.numSpecies : ℝ) ≤ 1 / 10 ^ 27
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH.** The Lean `Result` says only that Λ/N ≤ 10⁻²⁷ GeV. Nothing in `World` says the N species spread out evenly up to Λ, so calling Λ/N a "mean mass spacing" is an interpretation added in the English and comment, not something the model contains. The English also goes further than the theorem:
  - It says the species form a "practically continuous tower" that is packed tighter than "any energy resolution an experiment could reach." Those are physical claims the theorem never makes.
  - It says the spacing is "below 10⁻¹⁸ eV," but 10⁻²⁷ GeV is exactly 10⁻¹⁸ eV. The theorem only gives ≤, so "below" is stronger than what was proved. The headline's "below 1e-27 GeV" has the same problem.
  - The physical reading also clashes with the source. In Dvali–Redi, the ~10³² species are copies of the Standard Model, each with its own spectrum at roughly the usual Standard Model scales. They don't fill [0, Λ] evenly, so Λ/N isn't a meaningful level spacing in that scenario.
- **FROM_WILD.** The hypothesis does matter: the N=1 world shows the Result fails without a large N. But it is used in a trivial way. With the fixed constants, the species bound gives Λ/N = M_P/N^{3/2}, a strictly decreasing function of N. So "N ≥ 10³¹" turns into "Λ/N ≤ 1.22e19/10^46.5 ≈ 3.9e-28" by plugging in one number. This is the hypothesis's lower bound put through the model's own defining equation, which amounts to a numerical restatement. The upper bound N ≤ 10³³ is never used. No new physics comes from the wild part, only arithmetic on a quantity whose physical meaning isn't justified. Not worth keeping.
- **NOVELTY.** I ran one search, for the species bound, mass spacing, a quasi-continuum tower, and M_P/N^{3/2}. It found the standard species scale Λ = M_P/√N and related bounds, but no paper stating the M_P/N^{3/2} "spacing" as a result. Its absence is unsurprising, since the step from the standard bound to M_P/N^{3/2} is a single division by N. I didn't search the large-extra-dimension (KK) literature for a match. Relevant papers:
  - [arxiv.org/abs/0706.2050](https://www.arxiv.org/abs/0706.2050)
  - [ar5iv 0806.3801](https://ar5iv.labs.arxiv.org/html/0806.3801)
  - [arxiv.org/pdf/0806.3801](https://arxiv.org/pdf/0806.3801)
  - [ar5iv 0804.0769](https://ar5iv.labs.arxiv.org/html/0804.0769)
  - [ar5iv 0912.3167](https://ar5iv.arxiv.org/html/0912.3167)
  - [web3.arxiv 0912.3167](https://web3.arxiv.org/pdf/0912.3167)
  - [arxiv.org/pdf/0911.5045](https://arxiv.org/pdf/0911.5045)
  - [web3.arxiv 1206.2365](https://web3.arxiv.org/pdf/1206.2365)
  - [pdf.arxiv 2103.15668](https://pdf.arxiv.org/pdf/2103.15668)
  - [typeset.io species bound](https://typeset.io/pdf/black-hole-bound-on-the-number-of-species-and-quantum-1pieylo3kv.pdf)
