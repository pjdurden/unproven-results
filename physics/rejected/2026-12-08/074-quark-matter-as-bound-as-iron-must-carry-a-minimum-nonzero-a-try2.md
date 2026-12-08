# Quark matter as bound as iron must carry a minimum, nonzero amount of strangeness

- Hypothesis: #74 Strange matter is the true ground state ([file](../../hypotheses/074-strange-matter-is-the-true-ground-state.md), [Lean](../../formal/H074.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [074-quark-matter-as-bound-as-iron-must-carry-a-minimum-nonzero-a-try2.lean](074-quark-matter-as-bound-as-iron-must-carry-a-minimum-nonzero-a-try2.lean)

## Result

Assume bulk strange quark matter is the true ground state. Then there is a number ε > 0 with two properties:

1. Some neutral quark-matter composition with exactly ε strange quarks per baryon is at least as bound as ⁵⁶Fe.
2. Every neutral quark-matter composition at least as bound as ⁵⁶Fe has at least ε strange quarks per baryon.

So among quark matter that is energetically reachable from iron, the strangeness per baryon has a minimum, and that minimum is strictly positive. A trace of strangeness is never enough. Applied to iron's 56 baryons, property 2 says that any quark-matter state at or below iron's energy holds at least 56ε strange quarks. Strong interactions cannot create net strangeness, so a number of weak flavour changes proportional to A is needed before conversion pays off. The literature uses exactly this mechanism to explain why ordinary nuclei survive even when they are only metastable.

## How it follows from the hypothesis

1. Put the compositions into one set K: those that are neutral and have `quarkE ≤ nucE 26 56`. K is closed, because it is cut out by finitely many non-strict inequalities and equations in continuous functions, including `quarkE_cont`.
2. Neutrality forces every coordinate into [0, 3]. So K sits inside a product of compact intervals, which makes K compact.
3. The hypothesis supplies a neutral composition strictly below iron, so K is not empty. Without the hypothesis, K can be empty.
4. The strangeness coordinate ys is continuous, so it reaches a minimum on the compact, nonempty set K, at some point q. Call that minimum ε.
5. ε is not 0. If it were, q would be a neutral two-flavour composition with energy at most iron's. That contradicts `ud_unstable`. So ε > 0.
6. q lies in K, which gives property 1. Minimality of q over K gives property 2.

## Why the hypothesis is needed

Take a world where all quark matter sits at 940 MeV and every nucleus at 930 MeV. In that world no neutral composition is at or below iron, so property 1 fails and Result is false (`needs`).

The hypothesis is what makes K nonempty. The minimum it then produces is positive because of compactness together with the two-flavour premise. Without the hypothesis, the minimum strangeness has no nonempty set to be taken over.

```lean
/-- There is a strictly positive minimum strangeness per baryon `ε` for neutral bulk quark
matter at least as bound as ⁵⁶Fe: some such composition has exactly `ε`, and every such
composition has at least `ε`. -/
def Result (w : World) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧
    (∃ yu yd ye, Neutral yu yd ε ye ∧ w.quarkE yu yd ε ye ≤ w.nucE 26 56) ∧
    ∀ yu yd ys ye, Neutral yu yd ys ye → w.quarkE yu yd ys ye ≤ w.nucE 26 56 → ε ≤ ys
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The two numbered properties do match `Result`. The English claim then says more than `Result` does:
  - **"At least 56ε strange quarks" in iron.** `ε` is a bulk per-baryon quantity, defined in the A → ∞ limit with no surface or Coulomb terms. Multiplying it by A = 56 to make a statement about a finite nucleus is not in `Result`, and it is physically suspect for a system that small.
  - **"Weak flavour changes proportional to A are needed before conversion pays off."** `Result` says nothing about weak interactions, conversion paths or barriers.
  - **"The literature uses exactly this mechanism."** This is commentary, not part of the theorem.

  The claim says more than `Result` proves, so the answer is NO.
- **FROM_WILD.** Here is what each part of `Result` actually rests on:
  - **Compactness:** neutrality bounds every coordinate to [0, 3], and `quarkE_cont` gives closure. Both are modelling assumptions plus elementary analysis.
  - **ε > 0:** this comes only from `ud_unstable`, a background premise that is not the wild claim.
  - **The hypothesis** is used only to make K nonempty, i.e. to supply one neutral composition with `quarkE ≤ nucE(Fe)`. Its ground-state (minimiser) clause and its strict inequality are never used.

  So the theorem is really "if K is nonempty, then the continuous function ys attains a minimum on compact K, and that minimum is positive by the two-flavour premise". That is extreme-value-theorem bookkeeping, and the wild content of the hypothesis plays only an existence-witness role. It is also nearly circular. `ud_unstable` already says nothing at or below iron has ys = 0, so "anything at or below iron has strangeness bounded away from 0" is the background premise plus compactness.
- **NOVELTY.** The physics point is textbook Farhi–Jaffe (1984). Nuclei survive because reaching strange matter requires flavour changes of order A, i.e. an "A'th order weak interaction". The formalised content (minimum ys > 0 on a compact set) adds nothing to that. I only found secondary sources restating the argument, not the 1984 paper itself (Phys. Rev. D 30, 2379), but the idea is clearly standard.
- **Verdict:** not worth keeping. It is a decorative use of the hypothesis, and the English overclaims.

Sources:
- [arXiv:1605.00557, Strangeness in nuclear physics](https://arxiv.org/pdf/1605.00557)
- [FNAL Conf-91-349-A (A'th order weak interaction argument)](https://lss.fnal.gov/archive/1991/conf/Conf-91-349-A.pdf)
- [arXiv:hep-ph/0402234, NJL-model analysis of dense quark matter](https://arxiv.org/pdf/hep-ph/0402234)
- [NASA NTRS 19920002727](https://ntrs.nasa.gov/api/citations/19920002727/downloads/19920002727.pdf)
- [arXiv:astro-ph/0201126, Strangeness nucleation in neutron star matter](https://arxiv.org/pdf/astro-ph/0201126)
