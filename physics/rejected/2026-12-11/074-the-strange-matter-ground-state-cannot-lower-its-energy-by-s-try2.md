# The strange-matter ground state cannot lower its energy by shedding nuclei

- Hypothesis: #74 Strange matter is the true ground state ([file](../../hypotheses/074-strange-matter-is-the-true-ground-state.md), [Lean](../../formal/H074.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [074-the-strange-matter-ground-state-cannot-lower-its-energy-by-s-try2.lean](074-the-strange-matter-ground-state-cannot-lower-its-energy-by-s-try2.lean)

## Result
Assume the Bodmer–Witten hypothesis. Then there is a neutral bulk quark-matter composition containing strange quarks, with energy per baryon E₀, and a fixed gap δ > 0 with this property. Split a chunk of that matter into a fraction f of baryons bound in any nucleus (Z, A) and a remainder 1 − f of neutral quark matter of any composition. The products always cost at least f·δ per baryon:

E₀ + f·δ ≤ f·E_nuc(Z, A) + (1 − f)·E_quark(remainder), for every 0 ≤ f ≤ 1.

So strange matter is stable against every way of fragmenting into nuclei plus leftover quark matter. The energy penalty grows linearly with the fraction of baryons sent into nuclei. This is the energy condition behind strangelets that survive while travelling through space: the leftover piece can have any composition, strange or not, β-equilibrated or not, and no breakup into an atom plus a quark-matter fragment releases energy.

## How it follows from the hypothesis
1. The hypothesis gives a neutral composition p = (yu, yd, ys, ye) that minimises `quarkE` over all neutral compositions, with E₀ = quarkE(p) < E_Fe.
2. The composition contains strangeness, ys > 0. If ys = 0, then p would be neutral two-flavour matter. The background premise `ud_unstable` puts that strictly above iron, which contradicts E₀ < E_Fe.
3. Set δ = E_Fe − E₀. This is positive by step 1.
4. For any bound nucleus, `fe_min` gives E_Fe ≤ E_nuc(Z, A). Multiplying by f ≥ 0 gives f·E_Fe ≤ f·E_nuc.
5. For any neutral remainder q, the minimising property gives E₀ ≤ quarkE(q). Multiplying by 1 − f ≥ 0 gives (1 − f)E₀ ≤ (1 − f)quarkE(q).
6. Adding steps 4 and 5 gives E₀ + f(E_Fe − E₀) ≤ f·E_nuc + (1 − f)·quarkE(q). That is the claim.

## Why the hypothesis is needed
The proof uses both parts of the hypothesis. Being a global minimiser controls the remainder for every possible composition (step 5). Lying below iron gives the gap and controls the nuclear fragment (steps 3 and 4). To see that the Result can fail, take a World where all quark matter sits at 940 MeV and all nuclei at 930 MeV. That World satisfies every background premise. Setting f = 1 would then require 940 + δ ≤ 930 with δ > 0, which is impossible. In such a World, any quark matter can lower its energy by turning into nuclei, which is the ordinary state of affairs.

```lean
/-- Fission stability of strange matter: some neutral composition with strange quarks has a
gap `δ > 0` such that breaking it into a fraction `f` of baryons bound in any nucleus plus a
fraction `1 - f` of neutral quark matter of any composition costs at least `f * δ` per baryon. -/
def Result (w : World) : Prop :=
  ∃ yu yd ys ye, Neutral yu yd ys ye ∧ 0 < ys ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ Z A, w.bound Z A → ∀ a b c d, Neutral a b c d → ∀ f : ℝ, 0 ≤ f → f ≤ 1 →
      w.quarkE yu yd ys ye + f * δ ≤ f * w.nucE Z A + (1 - f) * w.quarkE a b c d
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH.** The formal content of the English matches Result: a strange composition (ys > 0), a gap δ > 0, and the inequality for all bound (Z, A), all neutral remainders and all f ∈ [0,1]. The physical reading goes further than Result does:
- **Strangelets in space.** The English calls this "the energy condition behind strangelets that survive while travelling through space." The World is explicitly bulk only (A → ∞, no surface or Coulomb terms). Finite strangelets depend on surface energy, curvature energy and Coulomb energy, and those can destabilise small A. Result says nothing about them.
- **"Split a chunk."** Result does not conserve baryon number per flavour, charge or strangeness between the parent and the products. It is not a statement about physical breakup channels. It only compares energy-per-baryon numbers. Calling it "stable against every way of fragmenting" makes it sound like a fission or decay-channel analysis, which it is not.
- **"Penalty grows linearly."** This is only a lower bound, f·δ with δ = E_Fe − E₀. Nothing in Result describes how the actual penalty grows.

Under the rule "if unsure, NO", the answer is NO.

**FROM_WILD.** Result uses the hypothesis, since it fails in the `notAlways` World, but only trivially. The hypothesis says there is a global minimiser E₀ of quarkE with E₀ < E_Fe. Result is that same statement written as a convex combination. Take E₀ ≤ quarkE(q) and E₀ + δ ≤ E_nuc with δ = E_Fe − E₀, weight them by (1 − f) and f, and add. That is two lines of linear arithmetic, and it is logically equivalent to "E₀ is below every nucleus and every quark composition." The f = 1 case is exactly the hypothesis's "below iron" clause, and the f = 0 case is exactly the minimiser clause. The ys > 0 part comes straight from the background axiom `ud_unstable`, not from the wild claim. So Result is a restatement of the hypothesis with no new physics.

**NOVELTY.** "Absolutely stable" strange matter has been defined since Witten (1984) and Farhi & Jaffe (1984) by exactly this condition: bulk energy per baryon below ⁵⁶Fe (about 930 MeV) and below two-flavour quark matter. Stability against conversion to nuclei or other quark phases is built into that definition, and the convex-combination form adds nothing. Nobody would write it up as a separate result. My search turned up the original paper and later reviews that use the 930 MeV benchmark. I found no source that states the f-weighted inequality explicitly, but it is the textbook criterion in trivially extended form.

Searched: "Farhi Jaffe 1984 strange matter absolutely stable energy per baryon below 56Fe stable against fission into nuclei".

Recommendation: discard. Result is the hypothesis with the definition unfolded, and its physical gloss (surviving strangelets, fragmentation channels) is not supported by a bulk-only model with no conservation constraints.

Sources:
- [Farhi & Jaffe, Strange Matter, PRD 30, 2379 (1984)](https://link.aps.org/doi/10.1103/PhysRevD.30.2379)
- [Strange quark matter as dark matter: 40 years later, a reappraisal (arXiv:2404.12094)](https://arxiv.org/pdf/2404.12094)
- [hep-ph/9810529](https://arxiv.org/pdf/hep-ph/9810529v1)
- [Fermilab Pub-88-058-A](https://lss.fnal.gov/archive/1988/pub/Pub-88-058-A.pdf)
- [Stable quark matter in cosmic rays? (astro-ph/0512512)](https://arxiv.org/pdf/astro-ph/0512512)
